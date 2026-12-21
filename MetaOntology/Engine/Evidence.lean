import MetaOntology.Engine.Report
import MetaOntology.Logic.Context

/-!
# Active Evidence Discrimination & Auto Ontology MCP Re-verification

1. Ranks candidate discriminating cases that best split competing hypotheses
   (symmetric twins, ambiguous/unconfirmed relations, multi-hypothesis pairs)
   so each observed case resolves as many hypotheses as possible.
2. Re-verifies sourced evidence records obtained from Auto Ontology MCP:
   - Requires non-empty provenance (`source` + `quote` or `table` + `record_key`).
   - Never treats `"absent"` / missing records as negation (`Rule.notA`); only
     explicitly sourced negative records (`"explicit_negative"`) or logical
     disjointness from positive records can refute membership.
   - Re-judges each verified evidence record against the workspace's Lean rules.
-/

namespace MetaOntology

open Lean (Json)

/-- A ranked probe/case suggestion to discriminate among competing mapping hypotheses. -/
structure Discriminator where
  rank : Nat := 0
  source : String
  target : String
  reason : String
  /-- Competing hypotheses (e.g., `["same", "narrower", "broader", "disjoint"]` or twin swap). -/
  hypotheses : Array String
  /-- Worst-case hypotheses eliminated by a single observation (max-min split). -/
  minEliminated : Nat
  /-- Maximum hypotheses eliminated (including hierarchy/transitivity cascade). -/
  maxEliminated : Nat
  /-- Expected hypotheses resolved per observed case (scaled x100). -/
  expectedScore : Nat
  /-- Concrete probe to run in Auto Ontology MCP. -/
  aomProbe : String
  deriving Inhabited, Repr

/-- Count how many sibling/subclass mappings in `a.decisions` share an endpoint with `(x, y)`
or lie below `x`/`y` in their ontology hierarchies (cascade resolution potential). -/
private def cascadePotential (a : Analysis) (x y : Nat) : Nat := Id.run do
  let c := a.ctx
  let ox := c.ontoOfTerm x
  let oy := c.ontoOfTerm y
  let kbX := c.alone.getD ox {}
  let kbY := c.alone.getD oy {}
  let belowX := kbX.classesBelow #[x]
  let belowY := kbY.classesBelow #[y]
  let mut extra := 0
  for d in a.decisions do
    if d.status == .unconfirmed || d.residual then
      if (belowX.contains d.cand.src || belowY.contains d.cand.dst ||
          belowX.contains d.cand.dst || belowY.contains d.cand.src) &&
         !(d.cand.src == x && d.cand.dst == y) then
        extra := extra + 1
  return extra

/-- Rank discriminating probes across all residual and unconfirmed mappings. -/
def rankDiscriminators (a : Analysis) : Array Discriminator := Id.run do
  let c := a.ctx
  let mut out : Array Discriminator := #[]
  for d in a.decisions do
    if !d.residual && d.status != .unconfirmed then continue
    let src := c.label d.cand.src
    let dst := c.label d.cand.dst
    let srcName := (c.term d.cand.src).name
    let dstName := (c.term d.cand.dst).name
    let cascade := cascadePotential a d.cand.src d.cand.dst
    let (hyps, minElim, maxElim, probe) :=
      if d.reason == "symmetric" then
        let twinName := (d.twin.map c.label).getD "twin"
        (#[s!"{src}={dst}", s!"{src}={twinName}"],
         1 + cascade, 2 + cascade,
         s!"Query Auto Ontology MCP for one entity key of {srcName} and check whether it appears in {dstName} or {twinName}.")
      else if d.reason == "indistinguishable" then
        let rivalName := (d.rival.map (c.label ·.1)).getD "rival"
        let rivalOf := match d.rival with | some (_, false) => src | _ => dst
        (#[s!"{src}={dst}", s!"{rivalOf}~{rivalName}"],
         1 + cascade, 2 + cascade,
         s!"Query Auto Ontology MCP for one entity key that is in {rivalOf} or {rivalName} but not in both.")
      else if d.reason == "cases_not_independent" then
        -- the cases were typed by an AI: one thing a person puts in both classes, or a
        -- person's line for the mapping, decides it (`MatchRule`)
        (#[s!"{src}={dst}", s!"{src}~{dst}"],
         1 + cascade, 1 + cascade,
         s!"Ask a person whether one thing typed as {srcName} is also a {dstName}; put it in decisions/ with both classes in `in`.")
      else if d.reason == "ai_cases_disagree" then
        -- only AI-typed cases downgrade it: one case a person types, or a person's line
        -- for the mapping, decides it (`DataRule`)
        (#[s!"{src}={dst}", s!"{src}~{dst}"],
         1 + cascade, 1 + cascade,
         s!"Ask a person whether one thing typed as {srcName} but not as {dstName} (or the other way) really is not one; put it in decisions/.")
      else if d.reason == "data_and_definition_disagree" then
        (#["same", "narrower", "broader", "overlaps"],
         2 + cascade, 3 + cascade,
         s!"Query Auto Ontology MCP for provenance quotes of keys present in {srcName} but missing in {dstName} to distinguish open-world absence from genuine exclusion.")
      else
        (#["same", "narrower", "broader", "overlaps", "disjoint"],
         2 + cascade, 4 + cascade,
         s!"Query Auto Ontology MCP for one shared key instance of {srcName} and check membership in {dstName}.")
    -- Balanced split score: favor high worst-case elimination and high total cascade
    let score := minElim * 100 + maxElim * 25
    out := out.push {
      source := src,
      target := dst,
      reason := if d.reason.isEmpty then "unconfirmed" else d.reason,
      hypotheses := hyps,
      minEliminated := minElim,
      maxEliminated := maxElim,
      expectedScore := score,
      aomProbe := probe
    }
  let sorted := out.qsort fun x y =>
    x.expectedScore > y.expectedScore ||
    (x.expectedScore == y.expectedScore && s!"{x.source}|{x.target}" < s!"{y.source}|{y.target}")
  let mut ranked : Array Discriminator := #[]
  for i in [0:sorted.size] do
    ranked := ranked.push { sorted[i]! with rank := i + 1 }
  return ranked

def discriminatorJson (d : Discriminator) : Json :=
  Json.mkObj [
    ("rank", Json.num d.rank),
    ("source", Json.str d.source),
    ("target", Json.str d.target),
    ("reason", Json.str d.reason),
    ("competing_hypotheses", jsonStrs d.hypotheses),
    ("min_hypotheses_eliminated", Json.num d.minEliminated),
    ("max_hypotheses_eliminated", Json.num d.maxEliminated),
    ("priority_score", Json.num d.expectedScore),
    ("aom_probe", Json.str d.aomProbe)]

/-- Result of re-verifying one sourced evidence record from Auto Ontology MCP. -/
structure VerifiedEvidence where
  entityKey : String
  concept : String
  polarity : String
  source : String
  quote : String
  table : String
  recordKey : String
  /-- `"verified"`, `"absent_not_negated"`, `"rejected_unsourced"`, `"contradicts_rules"` -/
  verdict : String
  detail : String
  deriving Inhabited, Repr

/-- Re-verify sourced evidence records obtained from Auto Ontology MCP against the
workspace's Lean rules, strictly enforcing open-world non-negation for absent records. -/
def verifyAomEvidence (a : Analysis) (evJson : Json) : Array VerifiedEvidence := Id.run do
  let c := a.ctx
  let ws := c.ws
  let recs := jArr evJson "records"
  let mut out : Array VerifiedEvidence := #[]
  for r in recs do
    let key := (jStr r "entity_key").getD ((jStr r "key").getD "")
    let concept := (jStr r "concept").getD ((jStr r "class").getD "")
    let polarity := ((jStr r "polarity").getD "positive").toLower
    let source := trimWs ((jStr r "source").getD "")
    let quote := trimWs ((jStr r "quote").getD "")
    let table := trimWs ((jStr r "table").getD "")
    let recKey := trimWs ((jStr r "record_key").getD "")
    let hasProvenance := (!source.isEmpty && !quote.isEmpty) || (!table.isEmpty && !recKey.isEmpty)
    if polarity == "absent" || polarity == "missing" || polarity == "unrecorded" then
      -- Open-world rule: missing records are NEVER treated as negation (`notA`)!
      out := out.push {
        entityKey := key, concept := concept, polarity := polarity,
        source := source, quote := quote, table := table, recordKey := recKey,
        verdict := "absent_not_negated",
        detail := "Open-world semantics (MetaOntology.open_world_absence_not_negation): missing record is not treated as negation."
      }
      continue
    if !hasProvenance then
      out := out.push {
        entityKey := key, concept := concept, polarity := polarity,
        source := source, quote := quote, table := table, recordKey := recKey,
        verdict := "rejected_unsourced",
        detail := "Evidence rejected: requires non-empty (source + quote) or (table + record_key)."
      }
      continue
    match resolveRef ws concept with
    | none =>
      out := out.push {
        entityKey := key, concept := concept, polarity := polarity,
        source := source, quote := quote, table := table, recordKey := recKey,
        verdict := "rejected_unsourced",
        detail := s!"Concept '{concept}' cannot be resolved in the workspace."
      }
    | some cid =>
      -- Check consistency of adding this evidence against the merged KB
      let ii := (ws.sig.inds.get? s!"key:{key}").getD (ws.sig.indNames.size + out.size + 1)
      let evRule : Rule :=
        if polarity == "explicit_negative" || polarity == "negative" then .notA ii cid
        else .isA ii cid
      let kb' := a.kb.add ⟨evRule, s!"aom_evidence:{source}"⟩
      match kb'.incons (some #[ii]) with
      | some _ =>
        out := out.push {
          entityKey := key, concept := concept, polarity := polarity,
          source := source, quote := quote, table := table, recordKey := recKey,
          verdict := "contradicts_rules",
          detail := s!"Sourced evidence contradicts merged rules for {concept} on key {key}."
        }
      | none =>
        out := out.push {
          entityKey := key, concept := concept, polarity := polarity,
          source := source, quote := quote, table := table, recordKey := recKey,
          verdict := "verified",
          detail := s!"Re-verified against Lean KB ({if polarity == "explicit_negative" || polarity == "negative" then "explicit negation" else "positive membership"})."
        }
  return out

def verifiedEvidenceJson (v : VerifiedEvidence) : Json :=
  Json.mkObj [
    ("entity_key", Json.str v.entityKey),
    ("concept", Json.str v.concept),
    ("polarity", Json.str v.polarity),
    ("source", Json.str v.source),
    ("quote", Json.str v.quote),
    ("table", Json.str v.table),
    ("record_key", Json.str v.recordKey),
    ("verdict", Json.str v.verdict),
    ("detail", Json.str v.detail)]

/-- Full evidence analysis JSON: ranked discriminators + re-verified AOM evidence. -/
def runEvidenceReport (a : Analysis) (aomEv? : Option Json := none) : Json :=
  let discs := rankDiscriminators a
  let ver := match aomEv? with | some j => verifyAomEvidence a j | none => #[]
  let nVer := (ver.filter (·.verdict == "verified")).size
  let nAbs := (ver.filter (·.verdict == "absent_not_negated")).size
  let nRej := (ver.filter (·.verdict == "rejected_unsourced")).size
  let nCon := (ver.filter (·.verdict == "contradicts_rules")).size
  Json.mkObj [
    ("open_world_theorem", Json.str "MetaOntology.open_world_absence_not_negation"),
    ("discriminators_count", Json.num discs.size),
    ("discriminators", Json.arr (discs.map discriminatorJson)),
    ("aom_evidence_summary", Json.mkObj [
      ("total", Json.num ver.size),
      ("verified", Json.num nVer),
      ("absent_not_negated", Json.num nAbs),
      ("rejected_unsourced", Json.num nRej),
      ("contradicts_rules", Json.num nCon)]),
    ("aom_evidence", Json.arr (ver.map verifiedEvidenceJson))]

end MetaOntology
