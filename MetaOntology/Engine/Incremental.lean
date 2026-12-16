import MetaOntology.Engine.Report

/-!
# Incremental Change Impact Tracking & Selective Re-verification

Tracks rule-level changes from `--baseline` to:
- affected proofs (`affected_proofs` vs `reused_proofs`)
- affected mappings (`affected_mappings` vs `unchanged_mappings`)
- affected queries (`affected_queries` vs `unchanged_queries`)
- affected ontology reports (`affected_reports` vs `unchanged_reports`)

Also supports incremental check execution where mappings and proofs whose
rule dependencies did not change reuse baseline verdicts/proofs, while
guaranteeing equivalence with a full re-check.
-/

namespace MetaOntology

open Lean (Json)

/-- Canonical rule fingerprint string for rule-level diffing. -/
def ruleFingerprint (c : Ctx) (rr : RuleRec) : String :=
  s!"{rr.src}|{c.ruleText .en rr.rule}"

/-- Build per-ontology rule fingerprints for `evidence.json`. -/
def ontologyRulesJson (c : Ctx) : Json :=
  Json.mkObj (c.ws.ontos.toList.map fun o =>
    let fps := (o.rules.map (ruleFingerprint c)).qsort (· < ·)
    (o.name, jsonStrs fps))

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

/-- Compute fine-grained rule-change impact against `baseReport` and `baseEvidence`,
and optionally a `queriesJson` file (`{"queries": [...]}`). -/
def computeImpact (r : Run) (baseReport : Json) (baseEvidence : Option Json)
    (queriesJson : Option Json := none) (elapsedMs : Nat := 0) : ImpactReport := Id.run do
  let c := r.a.ctx
  -- 1. Diff rules per ontology
  let mut added : Array (String × String) := #[]
  let mut removed : Array (String × String) := #[]
  let mut changedOntos : Std.HashSet String := {}
  let baseOntoRules := match baseEvidence with
    | some ev => ev.getObjValD "ontology_rules"
    | none => .null
  for o in c.ws.ontos do
    let curSet : Std.HashSet String := (o.rules.map (ruleFingerprint c)).foldl (·.insert ·) {}
    let oldArr := jStrs baseOntoRules o.name
    let oldSet : Std.HashSet String := oldArr.foldl (·.insert ·) {}
    let mut ontoChanged := false
    for fp in curSet.toArray.qsort (· < ·) do
      if !oldSet.contains fp then
        added := added.push (o.name, fp)
        ontoChanged := true
    for fp in oldSet.toArray.qsort (· < ·) do
      if !curSet.contains fp then
        removed := removed.push (o.name, fp)
        ontoChanged := true
    if ontoChanged then
      changedOntos := changedOntos.insert o.name

  -- 2. Affected vs unchanged mappings (by evidence_hash or changed ontology dependency)
  let mut oldHashes : Std.HashMap String String := {}
  for m in jArr baseReport "mappings" do
    let k := s!"{(jStr m "source").getD ""}|{(jStr m "target").getD ""}"
    oldHashes := oldHashes.insert k ((jStr m "evidence_hash").getD "")
  let mut affMaps : Array String := #[]
  let mut unchMaps : Array String := #[]
  let mut affTerms : Std.HashSet String := {}
  for d in r.a.decisions do
    let srcLbl := c.label d.cand.src
    let dstLbl := c.label d.cand.dst
    let k := s!"{srcLbl}|{dstLbl}"
    let os := c.ontoOfTerm d.cand.src
    let od := c.ontoOfTerm d.cand.dst
    let hashChanged := oldHashes.get? k != some d.hash
    let ontoTouched := changedOntos.contains os || changedOntos.contains od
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
  for it in r.items do
    let curRs := it.rules.map fun rr => c.ruleText r.lang rr.rule
    let touchesChanged := it.ontos.any (changedOntos.contains ·)
    if touchesChanged || oldItemRules.get? it.id != some curRs then
      affProofs := affProofs.push it.leanName
    else
      reusedProofs := reusedProofs.push it.leanName
  for cp in r.consistency do
    let touchesChanged := cp.target == "merged" && !changedOntos.isEmpty || changedOntos.contains cp.target
    for comp in cp.components do
      if !comp.leanName.isEmpty then
        if touchesChanged then affProofs := affProofs.push comp.leanName
        else reusedProofs := reusedProofs.push comp.leanName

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
  for o in c.ws.ontos do
    let repFile := s!"ontologies/{o.name}.md"
    let hasAffMap := affMaps.any fun k =>
      k.startsWith s!"{o.name}:" || (k.splitOn s!"|{o.name}:").length > 1
    if changedOntos.contains o.name || hasAffMap then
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

/-- Run kernel verification incrementally: only compile & verify proofs in
`affectedProofs`, reusing baseline kernel-verified status for `reusedProofs`. -/
def runKernelIncremental (a : Analysis) (items : Array Item) (outDir : System.FilePath)
    (baseReport : Json) (changedOntos : Std.HashSet String)
    (factConflicts : Array FactConflict := #[]) : IO KernelResult := do
  -- Identify which items & consistency targets already passed kernel check in baseline
  -- and are completely untouched by `changedOntos`.
  let mut baseKernelItems : Std.HashSet String := {}
  let mut baseItemRules : Std.HashMap String (Array String) := {}
  for it in jArr baseReport "items" do
    let id := (jStr it "id").getD ""
    if jStr it "level" == some "kernel proof" then
      baseKernelItems := baseKernelItems.insert id
    let rs := (jArr it "rules").map fun x => (jStr x "sentence").getD ""
    baseItemRules := baseItemRules.insert id rs

  let mut baseConsVerified : Std.HashSet String := {}
  for cp in jArr baseReport "consistency" do
    let tgt := (jStr cp "target").getD ""
    if jStr cp "level" == some "kernel proof" && !changedOntos.contains tgt && tgt != "merged" then
      baseConsVerified := baseConsVerified.insert tgt

  let mut affectedItems : Array Item := #[]
  let mut reusedItems : Std.HashSet String := {}
  let mut reusedVerdicts : Std.HashMap (String × Nat) String := {}
  let mut reusedProved := 0
  let mut reusedRefuted := 0
  for it in items do
    let curRs := it.rules.map fun rr => a.ctx.ruleText .en rr.rule
    let untouched := !(it.ontos.any (changedOntos.contains ·)) &&
                     baseKernelItems.contains it.id &&
                     baseItemRules.get? it.id == some curRs
    if untouched then
      reusedItems := reusedItems.insert it.id
      for idx in [0:it.verdicts.size] do
        let v := it.verdicts[idx]!
        if idx == 0 && v.verdict == "proved" then
          reusedVerdicts := reusedVerdicts.insert (it.id, idx) it.leanName
          reusedProved := reusedProved + 1
        else if v.verdict == "refuted" then
          reusedVerdicts := reusedVerdicts.insert (it.id, idx) (it.verdictLeanName idx)
          reusedRefuted := reusedRefuted + 1
    else
      affectedItems := affectedItems.push it

  -- Filter consistency proofs: only build/verify targets touched by changedOntos
  let allCons := buildConsistencyProofs a
  let mut affectedCons : Array ConsistencyProof := #[]
  let mut reusedCons : Array ConsistencyProof := #[]
  let mut reusedConsCount := 0
  for cp in allCons do
    if baseConsVerified.contains cp.target then
      let marked := { cp with components := cp.components.map fun comp =>
        if !comp.leanName.isEmpty && comp.model.isSome then { comp with kernelVerified := true } else comp }
      reusedConsCount := reusedConsCount + (marked.components.filter (·.kernelVerified)).size
      reusedCons := reusedCons.push marked
    else
      affectedCons := affectedCons.push cp

  -- Filter fact conflicts: reuse baseline kernel-verified ones untouched by changedOntos
  let mut baseKernelFcs : Std.HashSet String := {}
  for fc in jArr baseReport "fact_conflicts" do
    let id := (jStr fc "id").getD ""
    if jStr fc "level" == some "kernel proof" then
      baseKernelFcs := baseKernelFcs.insert id
  let mut affectedFcs : Array FactConflict := #[]
  let mut reusedFcs : Std.HashSet String := {}
  for fc in factConflicts do
    if fc.rules.isEmpty then continue
    let untouched := !changedOntos.contains fc.left.onto && !changedOntos.contains fc.right.onto &&
                     baseKernelFcs.contains fc.id
    if untouched then
      reusedFcs := reusedFcs.insert fc.id
      reusedProved := reusedProved + 1
    else
      affectedFcs := affectedFcs.push fc

  -- Run kernel only on affected items, fact conflicts & consistency targets;
  -- the closed-world sources are cheap and always proved again
  let cwSrcs := (closedWorldSources a.ctx.ws.ontos).filter (·.kernelOk)
  let mut subRes : KernelResult := { consistency := affectedCons }
  if !affectedItems.isEmpty || !affectedFcs.isEmpty || !affectedCons.isEmpty || !cwSrcs.isEmpty then
    let src := kernelSource affectedItems affectedCons affectedFcs cwSrcs
    if !(declaredTheorems src).isEmpty then
      IO.FS.createDirAll (outDir / "proofs")
      let file := outDir / "proofs" / "Proofs.lean"
      if let some root ← toolRoot then
        match ← checkWithLean root file src with
        | .ok (ok, audit) =>
          let mut itemSet : Std.HashSet String := {}
          let mut vMap : Std.HashMap (String × Nat) String := {}
          let mut fcSet : Std.HashSet String := {}
          let mut pN := 0
          let mut rN := 0
          for it in affectedItems do
            for idx in [0:it.verdicts.size] do
              let v := it.verdicts[idx]!
              if idx == 0 && v.verdict == "proved" && ok.contains it.leanName then
                itemSet := itemSet.insert it.id
                vMap := vMap.insert (it.id, idx) it.leanName
                pN := pN + 1
              else if v.verdict == "refuted" && v.model.isSome && ok.contains (it.verdictLeanName idx) then
                vMap := vMap.insert (it.id, idx) (it.verdictLeanName idx)
                rN := rN + 1
          for fc in affectedFcs do
            if !ok.contains fc.leanName then continue
            fcSet := fcSet.insert fc.id
            pN := pN + 1
          let consV := affectedCons.map fun cp =>
            { cp with components := cp.components.map fun comp =>
                if !comp.leanName.isEmpty && comp.model.isSome && ok.contains comp.leanName then
                  { comp with kernelVerified := true } else comp }
          let cN := consV.foldl (fun acc cp => acc + (cp.components.filter (·.kernelVerified)).size) 0
          let mut cwSet : Std.HashSet String := {}
          for cs in cwSrcs do
            for n in cs.theorems do
              if ok.contains n then cwSet := cwSet.insert n
          subRes := { items := itemSet, verdicts := vMap, factConflicts := fcSet, consistency := consV,
                      provedCount := pN, refutedCount := rN, consistentCount := cN,
                      closedWorld := cwSet, axioms := audit }
        | .error note => subRes := { consistency := affectedCons, note := note }

  -- Merge reused + newly verified results
  let mut mergedItems := reusedItems
  for id in subRes.items.toArray do mergedItems := mergedItems.insert id
  let mut mergedVerdicts := reusedVerdicts
  for (k, v) in subRes.verdicts.toList do mergedVerdicts := mergedVerdicts.insert k v
  let mut mergedFcs := reusedFcs
  for id in subRes.factConflicts.toArray do mergedFcs := mergedFcs.insert id
  return {
    items := mergedItems,
    verdicts := mergedVerdicts,
    factConflicts := mergedFcs,
    consistency := reusedCons ++ subRes.consistency,
    provedCount := reusedProved + subRes.provedCount,
    refutedCount := reusedRefuted + subRes.refutedCount,
    consistentCount := reusedConsCount + subRes.consistentCount,
    note := subRes.note,
    closedWorld := subRes.closedWorld,
    axioms := subRes.axioms
  }

end MetaOntology
