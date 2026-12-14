import MetaOntology.Logic.Context
import MetaOntology.Engine.Report

/-!
# Scoped Context Check Engine

Reads seven-dimensional scope metadata (`time_from`, `time_until`, `org`,
`project`, `perspective`, `source`, `completeness`, `unit`) from ontology
manifests (`ontology.json`) and optional explicit `bridges.json` files, and
checks every cross-ontology mapping for scope compatibility.

When two ontologies have incompatible scopes and no explicit justified bridge
connects them, propagation is blocked (`blocked_unjustified`) in accordance
with `MetaOntology.no_unjustified_scope_propagation`.
-/

namespace MetaOntology

open Lean (Json)

/-- Parse a `Scope` from a JSON object (e.g., `scope` field in `ontology.json`). -/
def parseScopeJson (j : Json) : Scope :=
  let s := match j.getObjVal? "scope" with
    | .ok (.obj _) => j.getObjValD "scope"
    | _ => j
  { timeFrom := jStr s "time_from",
    timeUntil := jStr s "time_until",
    org := jStr s "org",
    project := jStr s "project",
    perspective := jStr s "perspective",
    source := jStr s "source",
    completeness := (jStr s "completeness").getD "open",
    unit := jStr s "unit" }

def scopeToJson (s : Scope) : Json :=
  Json.mkObj [
    ("time_from", match s.timeFrom with | some v => Json.str v | none => Json.null),
    ("time_until", match s.timeUntil with | some v => Json.str v | none => Json.null),
    ("org", match s.org with | some v => Json.str v | none => Json.null),
    ("project", match s.project with | some v => Json.str v | none => Json.null),
    ("perspective", match s.perspective with | some v => Json.str v | none => Json.null),
    ("source", match s.source with | some v => Json.str v | none => Json.null),
    ("completeness", Json.str s.completeness),
    ("unit", match s.unit with | some v => Json.str v | none => Json.null)]

/-- Load per-ontology scopes from `ontologies/<name>/ontology.json` and optional
explicit bridges from `bridges.json` in the workspace root. -/
def loadWorkspaceScopes (wsRoot : System.FilePath) (ws : Workspace) :
    IO (Std.HashMap String Scope × Array (String × String × String)) := do
  let mut scopes : Std.HashMap String Scope := {}
  for o in ws.ontos do
    let man := wsRoot / "ontologies" / o.name / "ontology.json"
    if ← man.pathExists then
      match ← (readJsonFile man).toBaseIO with
      | .ok (.ok j) =>
        scopes := scopes.insert o.name (parseScopeJson j)
      | _ => scopes := scopes.insert o.name {}
    else
      scopes := scopes.insert o.name {}
  let mut bridges : Array (String × String × String) := #[]
  let bfile := wsRoot / "bridges.json"
  if ← bfile.pathExists then
    match ← (readJsonFile bfile).toBaseIO with
    | .ok (.ok j) =>
      for b in jArr j "bridges" do
        let fromO := (jStr b "from").getD ""
        let toO := (jStr b "to").getD ""
        let just := trimWs ((jStr b "justification").getD "")
        if !fromO.isEmpty && !toO.isEmpty && !just.isEmpty then
          bridges := bridges.push (fromO, toO, just)
    | _ => pure ()
  return (scopes, bridges)

/-- Check scope propagation across all mappings in `a`. -/
def runContextCheck (wsRoot : System.FilePath) (a : Analysis) : IO Json := do
  let c := a.ctx
  let (scopes, bridges) := ← loadWorkspaceScopes wsRoot c.ws
  let findBridge (o1 o2 : String) : Option String :=
    (bridges.find? fun (a_, b_, _) => (a_ == o1 && b_ == o2) || (a_ == o2 && b_ == o1)).map (·.2.2)
  let mut rows : Array Json := #[]
  let mut nAllowed := 0
  let mut nBridged := 0
  let mut nBlocked := 0
  for d in a.decisions do
    if d.status == .discarded then continue
    let o1 := c.ontoOfTerm d.cand.src
    let o2 := c.ontoOfTerm d.cand.dst
    let s1 := scopes.getD o1 {}
    let s2 := scopes.getD o2 {}
    let mm := s1.mismatches s2
    let bridge? := findBridge o1 o2
    let (propagation, theorem_) :=
      if mm.isEmpty then
        ("allowed_compatible", "MetaOntology.bridge_enables_propagation")
      else if bridge?.isSome then
        ("allowed_via_bridge", "MetaOntology.bridge_enables_propagation")
      else
        ("blocked_unjustified", "MetaOntology.no_unjustified_scope_propagation")
    if propagation == "allowed_compatible" then nAllowed := nAllowed + 1
    else if propagation == "allowed_via_bridge" then nBridged := nBridged + 1
    else nBlocked := nBlocked + 1
    rows := rows.push (Json.mkObj [
      ("source", Json.str (c.label d.cand.src)),
      ("target", Json.str (c.label d.cand.dst)),
      ("relation", match d.rel with | some r => Json.str r.name | none => Json.null),
      ("source_ontology", Json.str o1),
      ("target_ontology", Json.str o2),
      ("mismatched_dimensions", jsonStrs mm.toArray),
      ("bridge_justification", match bridge? with | some j => Json.str j | none => Json.null),
      ("propagation", Json.str propagation),
      ("lean_theorem", Json.str theorem_)])
  let ontoScopesJson := Json.mkObj (c.ws.ontos.toList.map fun o =>
    (o.name, scopeToJson (scopes.getD o.name {})))
  return Json.mkObj [
    ("dimensions", jsonStrs #["time", "org", "project", "perspective", "source", "completeness", "unit"]),
    ("theorem_isolation", Json.str "MetaOntology.no_unjustified_scope_propagation"),
    ("theorem_bridge", Json.str "MetaOntology.bridge_enables_propagation"),
    ("allowed_compatible", Json.num nAllowed),
    ("allowed_via_bridge", Json.num nBridged),
    ("blocked_unjustified", Json.num nBlocked),
    ("ontology_scopes", ontoScopesJson),
    ("propagations", Json.arr rows)]

end MetaOntology
