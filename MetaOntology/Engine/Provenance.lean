import MetaOntology.Engine.Export
import MetaOntology.Logic.Preserve

/-!
# Derived outputs and statement patches

**Derived outputs.** Every output written from the working folder says what it
was made from: `derived_from` holds the tool, the file it was built from with
the SHA-256 of that file's bytes (the report, for an export), and every source
file with its SHA-256. `meta-ontology provenance <output> --folder <dir>` reads
it back and names each file whose bytes are no longer the ones recorded
(`Preserve.sourceChanges`), so a stale export is seen before it is used.

**Statement patches.** `meta-ontology diff <old> <new>` reads two files in any
notation the readers know and gives the statements to add and to remove
(`Preserve.diffFast`, equal to `Preserve.diff`): applied to the old file's
statements they give exactly the new ones (`Preserve.apply_diff_mem`), and
undone from the new ones they give the old ones back
(`Preserve.inv_apply_diff_mem`). Files that differ only in notation, order or
spacing give an empty patch. Statements with blank nodes have labels made up
by the reader, so they are compared with the labels erased, by count.
-/

namespace MetaOntology

open Lean (Json)

/-- The `derived_from` label of an output. -/
def derivedFrom (sources : Json) (fromFile : Option (String × String) := none)
    (counts : List (String × Json) := []) : Json :=
  Json.mkObj [
    ("derived", Json.bool true),
    ("tool", Json.str s!"meta-ontology {toolVersion}"),
    ("from", match fromFile with
      | some (f, h) => Json.mkObj [("file", Json.str f), ("sha256", Json.str h)]
      | none => Json.null),
    ("sources", sources),
    ("counts", Json.mkObj counts)]

/-- An export to auto-ontology-mcp, labelled with the report it was built from
(`reportFile` and the bytes read from it) and that report's sources. -/
def exportAomDerived (report : Json) (reportFile : String) (reportBytes : ByteArray) : Json :=
  let e := exportAom report
  let counts := [
    ("report_mappings", Json.num (jArr report "mappings").size),
    ("save_concept", Json.num (jArr e "save_concept").size),
    ("set_relationship", Json.num (jArr e "set_relationship").size),
    ("skipped", Json.num (jArr e "skipped").size)]
  e.setObjVal! "derived_from"
    (derivedFrom (report.getObjValD "sources") (some (reportFile, sha256HexOfBytes reportBytes)) counts)

/-- The fingerprints an output records: `derived_from.sources` of an export,
or `sources` of a report or a certificate. -/
def recordedSources (j : Json) : Option Json :=
  match (j.getObjValD "derived_from").getObjVal? "sources" with
  | .ok s@(.arr _) => some s
  | _ => match j.getObjVal? "sources" with
    | .ok s@(.arr _) => some s
    | _ => none

def changeJson : Preserve.Change → Json
  | .changed f was now => Json.mkObj [("kind", "changed"), ("file", Json.str f), ("was", Json.str was), ("now", Json.str now)]
  | .removed f was => Json.mkObj [("kind", "missing"), ("file", Json.str f), ("was", Json.str was)]
  | .added f now => Json.mkObj [("kind", "added"), ("file", Json.str f), ("now", Json.str now)]

/-- Compare what an output records with the folder as it is now (`ws`) and,
when the output names the file it was built from, with that file as it is now
(`fromNow`: its SHA-256, or none when it cannot be read). Fresh when nothing
changed. -/
def provenanceCheck (j : Json) (ws : Workspace) (fromNow : Option String) : Except String (Json × Bool) := do
  let some rec_ := recordedSources j
    | throw "the file records no sources: it is not a report, certificate or export of meta-ontology"
  let was := fingerprintsOf rec_
  let now := (ws.sources.map fun x => (x.file, x.sha256)).toList
  let changes := Preserve.sourceChanges was now
  let fromJ := (j.getObjValD "derived_from").getObjValD "from"
  let fromChange : Option Json := match jStr fromJ "file", jStr fromJ "sha256" with
    | some f, some h =>
      if fromNow == some h then none
      else some (Json.mkObj [("kind", if fromNow.isSome then "changed" else "missing"), ("file", Json.str f),
                             ("was", Json.str h), ("now", match fromNow with | some x => Json.str x | none => Json.null)])
    | _, _ => none
  let all := (changes.map changeJson).toArray ++ fromChange.toArray
  let fresh := all.isEmpty
  return (Json.mkObj [
    ("fresh", Json.bool fresh),
    ("recorded_files", Json.num was.length),
    ("folder_files", Json.num now.length),
    ("changes", Json.arr all),
    ("theorem", Json.str "MetaOntology.Preserve.sourceChanges_nil_iff")], fresh)

/-! ## Statement patches -/

def ntEscape (s : String) : String := Id.run do
  let mut out := ""
  for c in s.toList do
    out := match c with
      | '\\' => out ++ "\\\\" | '"' => out ++ "\\\"" | '\n' => out ++ "\\n"
      | '\r' => out ++ "\\r" | '\t' => out ++ "\\t" | c => out.push c
  return out

/-- A node in N-Triples, with `xsd:string` written as a plain literal and the
language tag in lower case, so notations that spell them differently agree. -/
def Node.toNt : Node → String
  | .iri s => s!"<{s}>"
  | .blank s => s!"_:{s}"
  | .lit v dt lang =>
    let q := "\"" ++ ntEscape v ++ "\""
    if !lang.isEmpty then q ++ "@" ++ lang.toLower
    else if dt.isEmpty || dt == V.xsd ++ "string" then q
    else q ++ s!"^^<{dt}>"

def Triple.toNt (t : Triple) : String := s!"{t.s.toNt} <{t.p}> {t.o.toNt} ."

def Node.isBlank : Node → Bool | .blank _ => true | _ => false

/-- A statement with its blank labels erased. -/
def Triple.shape (t : Triple) : String :=
  let n (x : Node) := if x.isBlank then "[]" else x.toNt
  s!"{n t.s} <{t.p}> {n t.o} ."

/-- One side of a diff: the file as read. -/
structure DiffSide where
  file : String
  sha256 : String
  bytes : Nat
  form : String
  ground : List String
  blankShapes : Array String

def readDiffSide (f : System.FilePath) (tag : String) (lim : ReadLimits) : IO (Except String DiffSide) := do
  let (src, b?, size) ← readSource f tag lim
  match src, b? with
  | .triples form ts _, some b =>
    let ts := dedupTriples ts
    let ground := (ts.filter fun t => !t.s.isBlank && !t.o.isBlank).map Triple.toNt
    let blank := ((ts.filter fun t => t.s.isBlank || t.o.isBlank).map Triple.shape).qsort (· < ·)
    -- the same statement can be spelled twice (an `xsd:string` and a plain literal)
    let ground := ground.foldl (fun (acc : Std.HashSet String × Array String) x =>
      if acc.1.contains x then acc else (acc.1.insert x, acc.2.push x)) ({}, #[]) |>.2
    return .ok { file := f.toString, sha256 := sha256HexOfBytes b, bytes := size, form := form,
                 ground := ground.toList, blankShapes := blank }
  | .unread why, _ => return .error s!"{f}: {why}"
  | _, _ => return .error s!"{f}: not a file of statements (it reads as a schema or a JSON document); diff compares RDF and OWL files"

/-- The patch from `old` to `new`, and whether they hold the same statements. -/
def diffSides (old new : DiffSide) : Json × Bool :=
  let p := Preserve.diffFast old.ground new.ground
  let sameGround := p.isEmpty
  let sameBlank := old.blankShapes == new.blankShapes
  let same := sameGround && sameBlank
  let side (d : DiffSide) := Json.mkObj [
    ("file", Json.str d.file), ("sha256", Json.str d.sha256), ("bytes", Json.num d.bytes),
    ("form", Json.str d.form), ("statements", Json.num (d.ground.length + d.blankShapes.size))]
  (Json.mkObj [
    ("old", side old), ("new", side new),
    ("same_bytes", Json.bool (old.sha256 == new.sha256)),
    ("same_statements", Json.bool same),
    ("added", jsonStrs (p.add.toArray.qsort (· < ·))),
    ("removed", jsonStrs (p.del.toArray.qsort (· < ·))),
    ("blank_node_statements", Json.mkObj [
      ("old", Json.num old.blankShapes.size), ("new", Json.num new.blankShapes.size),
      ("same_with_labels_erased", Json.bool sameBlank)]),
    ("theorems", jsonStrs #["MetaOntology.Preserve.apply_diff_mem", "MetaOntology.Preserve.inv_apply_diff_mem",
                            "MetaOntology.Preserve.diff_isEmpty_iff", "MetaOntology.Preserve.diffFast_eq"])], same)

end MetaOntology
