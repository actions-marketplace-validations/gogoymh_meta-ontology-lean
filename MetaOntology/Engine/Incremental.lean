import MetaOntology.Engine.Report

/-!
# Incremental Change Impact Tracking & Selective Re-verification

Tracks rule-level changes from `--baseline` to:
- affected proofs (`affected_proofs` vs `reused_proofs`)
- affected mappings (`affected_mappings` vs `unchanged_mappings`)
- affected queries (`affected_queries` vs `unchanged_queries`)
- affected ontology reports (`affected_reports` vs `unchanged_reports`)

What a run may reuse from its baseline, and how it stays equal to a full
check, is in `Cache.lean`.
-/

namespace MetaOntology

open Lean (Json)

/-- Impact report comparing current run against a baseline. -/
structure ImpactReport where
  changedOntologies : Array String := #[]
  addedRules : Array (String × String) := #[]
  removedRules : Array (String × String) := #[]
  affectedMappings : Array String := #[]
  unchangedMappings : Array String := #[]
  affectedProofs : Array String := #[]
  reusedProofs : Array String := #[]
  affectedQueries : Array String := #[]
  unchangedQueries : Array String := #[]
  affectedReports : Array String := #[]
  unchangedReports : Array String := #[]
  incrementalMs : Nat := 0
  deriving Inhabited

/-- What `computeImpact` reads of a run: small enough to keep in the cache, so
a run that reuses a whole earlier run (`Cache.lean`) computes the same impact. -/
structure ImpactInput where
  /-- ontology name and its rule fingerprints, in rule order -/
  ontos : Array (String × Array String) := #[]
  /-- per decision: source label, target label, evidence hash, source ontology, target ontology -/
  decisions : Array (Array String) := #[]
  /-- per item: id, Lean name, rule sentences, ontologies -/
  items : Array (String × String × Array String × Array String) := #[]
  /-- per consistency target: target and the Lean names of its components -/
  cons : Array (String × Array String) := #[]
  deriving Inhabited, BEq

def ImpactInput.ofRun (r : Run) : ImpactInput :=
  let c := r.a.ctx
  { ontos := c.ws.ontos.map fun o => (o.name, o.rules.map (ruleFingerprint c))
    decisions := r.a.decisions.map fun d =>
      #[c.label d.cand.src, c.label d.cand.dst, d.hash, c.ontoOfTerm d.cand.src, c.ontoOfTerm d.cand.dst]
    items := r.items.map fun it => (it.id, it.leanName, it.rules.map (fun rr => c.ruleText r.lang rr.rule), it.ontos)
    cons := r.consistency.map fun cp => (cp.target, (cp.components.map (·.leanName)).filter (!·.isEmpty)) }

def ImpactInput.toJson (x : ImpactInput) : Json :=
  Json.mkObj [
    ("ontologies", Json.arr (x.ontos.map fun (n, fps) => Json.arr #[Json.str n, jsonStrs fps])),
    ("decisions", Json.arr (x.decisions.map jsonStrs)),
    ("items", Json.arr (x.items.map fun (i, l, rs, os) => Json.arr #[Json.str i, Json.str l, jsonStrs rs, jsonStrs os])),
    ("consistency", Json.arr (x.cons.map fun (t, ns) => Json.arr #[Json.str t, jsonStrs ns]))]

private def jStrArr (j : Json) : Array String :=
  match j with
  | .arr a => a.filterMap fun x => match x with | .str s => some s | _ => none
  | _ => #[]

private def jAt (j : Json) (i : Nat) : Json :=
  match j with
  | .arr a => a.getD i .null
  | _ => .null

private def jS (j : Json) : String := match j with | .str s => s | _ => ""

def ImpactInput.ofJson (j : Json) : ImpactInput :=
  { ontos := (jArr j "ontologies").map fun x => (jS (jAt x 0), jStrArr (jAt x 1))
    decisions := (jArr j "decisions").map jStrArr
    items := (jArr j "items").map fun x => (jS (jAt x 0), jS (jAt x 1), jStrArr (jAt x 2), jStrArr (jAt x 3))
    cons := (jArr j "consistency").map fun x => (jS (jAt x 0), jStrArr (jAt x 1)) }

/-- Compute fine-grained rule-change impact of a run (`ImpactInput.ofRun`)
against `baseReport` and `baseEvidence`, and optionally a `queriesJson` file
(`{"queries": [...]}`). -/
def computeImpactOf (inp : ImpactInput) (baseReport : Json) (baseEvidence : Option Json)
    (queriesJson : Option Json := none) (elapsedMs : Nat := 0) : ImpactReport := Id.run do
  -- 1. Diff rules per ontology
  let mut added : Array (String × String) := #[]
  let mut removed : Array (String × String) := #[]
  let mut changedOntos : Std.HashSet String := {}
  let baseOntoRules := match baseEvidence with
    | some ev => ev.getObjValD "ontology_rules"
    | none => .null
  for (oName, fps) in inp.ontos do
    let curSet : Std.HashSet String := fps.foldl (·.insert ·) {}
    let oldArr := jStrs baseOntoRules oName
    let oldSet : Std.HashSet String := oldArr.foldl (·.insert ·) {}
    let mut ontoChanged := false
    for fp in curSet.toArray.qsort (· < ·) do
      if !oldSet.contains fp then
        added := added.push (oName, fp)
        ontoChanged := true
    for fp in oldSet.toArray.qsort (· < ·) do
      if !curSet.contains fp then
        removed := removed.push (oName, fp)
        ontoChanged := true
    if ontoChanged then
      changedOntos := changedOntos.insert oName

  -- 2. Affected vs unchanged mappings (by evidence_hash or changed ontology dependency)
  let mut oldHashes : Std.HashMap String String := {}
  for m in jArr baseReport "mappings" do
    let k := s!"{(jStr m "source").getD ""}|{(jStr m "target").getD ""}"
    oldHashes := oldHashes.insert k ((jStr m "evidence_hash").getD "")
  let mut affMaps : Array String := #[]
  let mut unchMaps : Array String := #[]
  let mut affTerms : Std.HashSet String := {}
  for d in inp.decisions do
    let srcLbl := d.getD 0 ""
    let dstLbl := d.getD 1 ""
    let k := s!"{srcLbl}|{dstLbl}"
    let hashChanged := oldHashes.get? k != some (d.getD 2 "")
    let ontoTouched := changedOntos.contains (d.getD 3 "") || changedOntos.contains (d.getD 4 "")
    if hashChanged || ontoTouched then
      affMaps := affMaps.push k
      affTerms := affTerms.insert srcLbl |>.insert dstLbl
    else
      unchMaps := unchMaps.push k

  -- 3. Affected vs reused proofs (items & consistency components)
  let mut oldItemRules : Std.HashMap String (Array String) := {}
  for it in jArr baseReport "items" do
    let id := (jStr it "id").getD ""
    let rs := (jArr it "rules").map fun x => (jStr x "sentence").getD ""
    oldItemRules := oldItemRules.insert id rs
  let mut affProofs : Array String := #[]
  let mut reusedProofs : Array String := #[]
  for (id, leanName, curRs, ontos) in inp.items do
    let touchesChanged := ontos.any (changedOntos.contains ·)
    if touchesChanged || oldItemRules.get? id != some curRs then
      affProofs := affProofs.push leanName
    else
      reusedProofs := reusedProofs.push leanName
  for (target, names) in inp.cons do
    let touchesChanged := target == "merged" && !changedOntos.isEmpty || changedOntos.contains target
    for n in names do
      if touchesChanged then affProofs := affProofs.push n
      else reusedProofs := reusedProofs.push n

  -- 4. Affected vs unchanged queries
  let mut affQueries : Array String := #[]
  let mut unchQueries : Array String := #[]
  if let some qj := queriesJson then
    for q in jArr qj "queries" do
      let qid := (jStr q "id").getD ""
      let srcO := (jStr q "source_ontology").getD ""
      let tgtO := (jStr q "target_ontology").getD ""
      let qStr := q.compress
      let termTouched := affTerms.toArray.any fun t => (qStr.splitOn t).length > 1
      if changedOntos.contains srcO || changedOntos.contains tgtO || termTouched then
        affQueries := affQueries.push qid
      else
        unchQueries := unchQueries.push qid

  -- 5. Affected vs unchanged ontology reports
  let mut affReports : Array String := #[]
  let mut unchReports : Array String := #[]
  for (oName, _) in inp.ontos do
    let repFile := s!"ontologies/{oName}.md"
    let hasAffMap := affMaps.any fun k =>
      k.startsWith s!"{oName}:" || (k.splitOn s!"|{oName}:").length > 1
    if changedOntos.contains oName || hasAffMap then
      affReports := affReports.push repFile
    else
      unchReports := unchReports.push repFile
  if !changedOntos.isEmpty || !affMaps.isEmpty then
    affReports := affReports.push "report.md" |>.push "report.json"
  else
    unchReports := unchReports.push "report.md" |>.push "report.json"

  return {
    changedOntologies := changedOntos.toArray.qsort (· < ·),
    addedRules := added,
    removedRules := removed,
    affectedMappings := affMaps.qsort (· < ·),
    unchangedMappings := unchMaps.qsort (· < ·),
    affectedProofs := affProofs.qsort (· < ·),
    reusedProofs := reusedProofs.qsort (· < ·),
    affectedQueries := affQueries.qsort (· < ·),
    unchangedQueries := unchQueries.qsort (· < ·),
    affectedReports := affReports.qsort (· < ·),
    unchangedReports := unchReports.qsort (· < ·),
    incrementalMs := elapsedMs
  }

/-- `computeImpactOf` on a run. -/
def computeImpact (r : Run) (baseReport : Json) (baseEvidence : Option Json)
    (queriesJson : Option Json := none) (elapsedMs : Nat := 0) : ImpactReport :=
  computeImpactOf (ImpactInput.ofRun r) baseReport baseEvidence queriesJson elapsedMs

def impactJson (imp : ImpactReport) : Json :=
  Json.mkObj [
    ("changed_ontologies", jsonStrs imp.changedOntologies),
    ("added_rules", Json.arr (imp.addedRules.map fun (o, r) => Json.mkObj [("ontology", Json.str o), ("rule", Json.str r)])),
    ("removed_rules", Json.arr (imp.removedRules.map fun (o, r) => Json.mkObj [("ontology", Json.str o), ("rule", Json.str r)])),
    ("affected_mappings", jsonStrs imp.affectedMappings),
    ("unchanged_mappings", jsonStrs imp.unchangedMappings),
    ("affected_proofs", jsonStrs imp.affectedProofs),
    ("reused_proofs", jsonStrs imp.reusedProofs),
    ("affected_queries", jsonStrs imp.affectedQueries),
    ("unchanged_queries", jsonStrs imp.unchangedQueries),
    ("affected_reports", jsonStrs imp.affectedReports),
    ("unchanged_reports", jsonStrs imp.unchangedReports),
    ("rechecked_count", Json.num (imp.affectedMappings.size + imp.affectedProofs.size)),
    ("reused_count", Json.num (imp.unchangedMappings.size + imp.reusedProofs.size)),
    ("incremental_ms", Json.num imp.incrementalMs)]

end MetaOntology
