import MetaOntology.Engine.Patch
import MetaOntology.Engine.Report

/-!
# Verdicts as native patches

`meta-ontology patch <folder>` takes the mappings a check proved (a match or a
difference: same, narrower, broader, disjoint) and writes each proved rule as a
snippet in the notation of the file each side was read from: a Turtle triple,
an OWL axiom in the file's own syntax, a LinkML `is_a`, a JSON Schema `allOf`, a
Neo4j OGS implied label. Only the proved rule, never a conversion of the
ontology. Each snippet is read back by the same reader, and offered only when
the reading adds exactly the intended rule (`Patch.validate`).
-/

namespace MetaOntology

namespace PatchRun

open Lean Patch

/-- One proved rule written for one side. -/
structure Out where
  mapping : String
  status : String
  side : String
  file : String
  rule : Rule
  nrule : NRule
  /-- each term as `Name (ontology)` -/
  names : Array String := #[]
  result : Except String (Snippet × Check)
  deriving Inhabited

/-- The rules a proved mapping states. -/
def rulesOf (rel : String) (s t : Nat) : Array Rule :=
  match rel with
  | "same" => #[.sub s t, .sub t s]
  | "narrower" => #[.sub s t]
  | "broader" => #[.sub t s]
  | "disjoint" => #[.disj s t]
  | _ => #[]

/-- The notation a snippet is written in: a JSON file read as JSON Schema is JSON Schema. -/
def formOf (ws : Workspace) (onto form : String) : String :=
  Patch.formFor form ((ws.ontos.find? (·.name == onto)).map (·.style) |>.getD "")

/-- The file of an ontology a snippet is written for: the first one read in a notation with a writer. -/
def fileOf (ws : Workspace) (onto : String) : Option (String × String) := do
  let on ← ws.ontos.find? (·.name == onto)
  let src ← ws.sources.find? fun s => Patch.forms.contains (formOf ws onto s.form) &&
    on.files.any fun f => f == s.file || f.endsWith ("/" ++ s.file)
  let full ← on.files.find? fun f => f == src.file || f.endsWith ("/" ++ src.file)
  return (full, formOf ws onto src.form)

def run (dir : System.FilePath) (report : Option System.FilePath) (work : System.FilePath) :
    IO (Array Out × Nat) := do
  let ws ← loadWorkspace dir
  let rep ← match report with
    | some f => do
      match Json.parse (← IO.FS.readFile f) with
      | .ok j => pure j
      | .error e => throw (IO.userError s!"{f}: {e}")
    | none => do
      let a ← analyze ws
      pure ({ a := a, items := buildItems a, lang := .en } : Run).json
  let g := ws.sig
  let mut texts : Std.HashMap String String := {}
  let mut outs : Array Out := #[]
  let mut proved := 0
  let mut k := 0
  for m in jArr rep "mappings" do
    let st := (jStr m "status").getD ""
    if st != "match" && st != "difference" then continue
    let rel := (jStr m "relation").getD ""
    let (some s, some t) := (g.lookup ((jStr m "source_iri").getD ""), g.lookup ((jStr m "target_iri").getD ""))
      | continue
    let rules := rulesOf rel s t
    if rules.isEmpty then continue
    proved := proved + 1
    let sentence := (jStr m "sentence").getD ""
    let sides := [(jStr m "source").getD "", (jStr m "target").getD ""].map fun x => (x.splitOn ":").headD ""
    for side in sides.eraseDups do
      for r in rules do
        -- a file states rules about its own terms: `A ⊑ B` goes where A is defined
        let r := match r with | .disj a b => if (g.term a).onto == side then r else .disj b a | _ => r
        let subject := r.terms.headD 0
        if (g.term subject).onto != side then continue
        k := k + 1
        let nr := NRule.ofRule g r
        let names := nr.terms.map fun t => match g.lookup t.iri with
          | some i => s!"{t.name} ({(g.term i).onto})" | none => t.name
        match fileOf ws side with
        | none =>
          outs := outs.push { mapping := sentence, status := st, side, file := "", rule := r, nrule := nr,
                              names, result := .error s!"{side} was not read from a file in a notation with a writer" }
        | some (file, form) =>
          let text ← match texts.get? file with
            | some x => pure x
            | none => do
              let x ← if Patch.isAxiomForm form then pure "" else IO.FS.readFile file
              texts := texts.insert file x
              pure x
          let home := match ws.ontos.find? (·.name == side) with
            | some on => (on.terms.filter fun i => (g.term i).kind.isClass && !(g.term i).iri.isEmpty).extract 0 3 |>.map fun i =>
                ({ iri := (g.term i).iri, name := (g.term i).name, isClass := true } : TRef)
            | none => #[]
          let foreign := nr.terms.filter (fun t => match g.lookup t.iri with
            | some i => (g.term i).onto != side | none => true) |>.map (·.iri)
          let res ← Patch.emitChecked (work / s!"p{k}") { form, text, home, foreign } nr
          outs := outs.push { mapping := sentence, status := st, side, file := relPath ws.root file, rule := r,
                              nrule := nr, names, result := res }
  logLine s!"patch: {proved} proved mappings, {outs.size} snippets, {(outs.filter fun o => match o.result with | .ok (_, c) => c.ok | _ => false).size} read back exactly"
  return (outs, proved)

def ruleText (o : Out) : String :=
  let name (i : Nat) := o.names.getD i (o.nrule.t i).name
  match o.nrule.rule with
  | .sub a b => s!"Every {name a} is {name b}"
  | .disj a b => s!"Nothing is both {name a} and {name b}"
  | _ => o.nrule.rule.toLean

def toJson (outs : Array Out) (proved : Nat) : Json :=
  let ok := outs.filter fun o => match o.result with | .ok (_, c) => c.ok | _ => false
  Json.mkObj [
    ("proved_mappings", Lean.toJson proved), ("snippets", Lean.toJson outs.size), ("read_back_exactly", Lean.toJson ok.size),
    ("patches", Json.arr (outs.map fun o => Json.mkObj ([
      ("mapping", Json.str o.mapping), ("status", Json.str o.status), ("ontology", Json.str o.side),
      ("file", Json.str o.file), ("rule", Json.str (ruleText o)),
      ("iris", Json.arr (o.nrule.terms.map (Json.str ·.iri)))] ++
      match o.result with
      | .ok (s, c) => [("form", Json.str s.form), ("how", Json.str s.how), ("text", Json.str s.text),
          ("read_back", Json.str (if c.ok then "exactly this rule" else c.why))]
      | .error e => [("none", Json.str e)])))]

def markdown (outs : Array Out) (proved : Nat) : String := Id.run do
  let ok := outs.filter fun o => match o.result with | .ok (_, c) => c.ok | _ => false
  let mut s := s!"### Patches for {proved} proved mappings\n\n{ok.size} of {outs.size} snippets read back as exactly the proved rule.\n"
  let mut last := ""
  for o in ok do
    if o.mapping != last then
      s := s ++ s!"\n**{o.mapping}**\n"
      last := o.mapping
    if let .ok (sn, _) := o.result then
      s := s ++ s!"\n- {ruleText o} → `{o.file}` ({sn.form}, {sn.how}):\n\n```\n{sn.text.trimAscii}\n```\n"
  let skipped := outs.filter fun o => match o.result with | .ok (_, c) => !c.ok | _ => true
  if !skipped.isEmpty then
    s := s ++ s!"\n{skipped.size} snippets not offered (no writer for that notation, or the read-back differs); see the JSON report.\n"
  return s

end PatchRun

end MetaOntology
