import MetaOntology.Engine.Report
import MetaOntology.Engine.ContextCheck
import MetaOntology.Logic.JsonCanon
import MetaOntology.Logic.ProofJson
import MetaOntology.Theorems
import MetaOntology.Logic.Preserve

/-!
# Verification certificates

`certificate_hash` is the SHA-256 of the certificate with that field removed,
written as compact JSON with object keys sorted. `content_hash` is the SHA-256
of an ontology's version, term names, and rules.

`sources` lists every file the certificate was made from with the SHA-256 of
its bytes, so a change to any byte of an input, even one that leaves every
rule as it was, makes `cert-verify --workspace` name that file
(`Preserve.sourceChanges`, proved to name every changed file and nothing else).

`cert-verify` checks the hash, rejects a number that is not a non-negative
integer, and rechecks every proof with `acceptCertEntry` (`cert_entry_sound`).
With `--workspace` it builds the certificate again and names every entry that
was added, removed, or changed, including a top-level field the rebuilt
certificate does not have. Only `proofs[].level` is not compared: it depends on
whether Lean is installed. Without `--workspace` the result says the source was not checked.

Each proof entry also carries `minimality` and, when it is `"proved"`, one model
per rule (`minimality_models`); `checkMinimality` reruns `minimalCheck` on them,
so a changed model or an added rule is refused (`minimal_of_check`).
-/

namespace MetaOntology

open Lean (Json)

def fnv64Hex (s : String) : String := Id.run do
  let mut h : UInt64 := 0xcbf29ce484222325
  for b in s.toUTF8.toList do
    h := h ^^^ b.toUInt64
    h := h * 0x100000001b3
  let hex := "0123456789abcdef".toList.toArray
  let mut out := ""
  for k in [0:16] do
    let shift : UInt64 := (15 - k).toUInt64 * 4
    let nib := ((h >>> shift) &&& 0xF).toNat
    out := out.push hex[nib]!
  return out

def computeCertHash (body : Json) : String :=
  sha256Hex (canonicalJson (jsonErase body "certificate_hash"))

def ontologyContentHash (c : Ctx) (o : Onto) : String :=
  let ver := if o.version.isEmpty then "unversioned" else o.version
  let termStrs := (o.terms.map fun i =>
    let t := c.term i
    s!"{i}\t{t.name}\t{t.iri}").qsort (· < ·)
  let ruleStrs := (o.rules.map fun rr => s!"{rr.src}:{rr.rule.toLean}").qsort (· < ·)
  let payload := s!"name={o.name}\nversion={ver}\nstyle={o.style}\nterms=" ++
    "\n".intercalate termStrs.toList ++ "\nrules=" ++ "\n".intercalate ruleStrs.toList
  sha256Hex payload

def isLocalAssumptionSrc (src : String) : Bool :=
  src == "the candidate mapping" || src.startsWith "held fact " || src.startsWith "shadow fact "

def localAssumptionIdxs (srcs : Array String) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  for i in [0:srcs.size] do
    if isLocalAssumptionSrc srcs[i]! then
      out := out.push i
  return out

private def verOf (o : Onto) : String :=
  if o.version.isEmpty then "unversioned" else o.version

private def rulesJson (rs : Array RuleRec) : Json × Json × Json :=
  let srcs := rs.map (·.src)
  (Json.arr (rs.map fun rr => rr.rule.toJson),
   Json.arr (srcs.map Json.str),
   Json.arr (localAssumptionIdxs srcs |>.map fun (i : Nat) => Json.num i))

private def proofJson (pf? : Option Proof) : Json :=
  match pf? with
  | some pf => pf.toJson
  | none => Json.null

def buildCertificate (r : Run) (scope : Scope := {}) : Json := Id.run do
  let a := r.a
  let c := a.ctx
  let ontos := c.ws.ontos.map fun o => Json.mkObj [
    ("name", Json.str o.name),
    ("version", Json.str (verOf o)),
    ("content_hash", Json.str (ontologyContentHash c o)),
    ("rule_count", Json.num o.rules.size)]
  let mappings := a.decisions.map fun d => Json.mkObj [
    ("id", Json.str (shortHash s!"{c.label d.cand.src}|{c.label d.cand.dst}")),
    ("source", Json.str (c.label d.cand.src)),
    ("target", Json.str (c.label d.cand.dst)),
    ("relation", match d.rel with | some x => Json.str x.name | none => Json.null),
    ("status", Json.str d.status.name),
    ("scope", Json.str d.scope),
    ("theorem", Json.str d.theorem_),
    ("evidence_hash", Json.str d.hash)]
  let mut depRules : Array Json := #[]
  let mut proofs : Array Json := #[]
  for it in r.items do
    let (rjs, srcs, locals) := rulesJson it.rules
    for rr in it.rules do
      depRules := depRules.push (Json.mkObj [
        ("from", Json.str rr.src),
        ("rule_lean", Json.str rr.rule.toLean),
        ("rule", rr.rule.toJson)])
    let v0 := (it.verdicts[0]?.map (·.verdict)).getD ""
    proofs := proofs.push (Json.mkObj [
      ("item_id", Json.str it.id),
      ("verdict", Json.str v0),
      ("claim", it.claim.toJson),
      ("rules", rjs),
      ("rule_sources", srcs),
      ("local_assumptions", locals),
      ("level", Json.str (r.itemLevel it)),
      ("proof", proofJson it.proof),
      ("proof_depth", Json.num it.proofDepth),
      ("minimality", Json.str (if it.minimality.proved then "proved" else "unchecked")),
      ("minimality_models", Json.arr (it.minimality.witnesses.map fun w => match w with
        | .ok m => m.toJson
        | .error _ => Json.null))])
  let scopeJson := Json.mkObj [
    ("time_from", match scope.timeFrom with | some s => Json.str s | none => Json.null),
    ("time_until", match scope.timeUntil with | some s => Json.str s | none => Json.null),
    ("org", match scope.org with | some s => Json.str s | none => Json.null),
    ("project", match scope.project with | some s => Json.str s | none => Json.null),
    ("perspective", match scope.perspective with | some s => Json.str s | none => Json.null),
    ("source", match scope.source with | some s => Json.str s | none => Json.null),
    ("completeness", Json.str scope.completeness),
    ("unit", match scope.unit with | some s => Json.str s | none => Json.null)]
  let assumptions := Json.arr #[
    Json.str "open_world_default: absence of a fact does not entail negation unless explicitly marked",
    Json.str "scope_isolation: conclusions apply only within the recorded scope unless a justified bridge exists",
    Json.str "soundness_kernel: proved claims rest on MetaOntology.proved_sound and MetaOntology.checkProof_sound"]
  let mut invConds : Array Json := #[]
  for o in c.ws.ontos do
    invConds := invConds.push (Json.mkObj [
      ("kind", Json.str "ontology_hash_change"),
      ("ontology", Json.str o.name),
      ("expected_hash", Json.str (ontologyContentHash c o)),
      ("expected_version", Json.str (verOf o))])
  invConds := invConds.push (Json.mkObj [
    ("kind", Json.str "source_bytes_change"),
    ("description", Json.str "Certificate is invalid when a file in sources no longer has its sha256; cert-verify --workspace names the file.")])
  invConds := invConds.push (Json.mkObj [
    ("kind", Json.str "scope_mismatch"),
    ("description", Json.str "Certificate is invalid if applied outside its recorded scope without a bridge.")])
  let mut terms : Array Json := #[]
  for i in [0:c.ws.sig.terms.size] do
    terms := terms.push (Json.mkObj [
      ("id", Json.num i),
      ("name", Json.str (c.ws.sig.label i))])
  let factConflicts := r.factConflicts.map fun fc =>
    let (rjs, srcs, locals) := rulesJson fc.rules
    Json.mkObj [
      ("id", Json.str fc.id),
      ("claim", Claim.incons.toJson),
      ("rules", rjs),
      ("rule_sources", srcs),
      ("local_assumptions", locals),
      ("proof", proofJson fc.proof),
      ("proof_depth", Json.num fc.proofDepth)]
  let consistency := r.consistency.map fun cp => Json.mkObj [
    ("target", Json.str cp.target),
    ("kind", Json.str cp.kind),
    ("scope", Json.str cp.scope),
    ("rule_count", Json.num cp.ruleCount),
    ("components", Json.arr (cp.components.map fun comp => Json.mkObj [
      ("index", Json.num comp.index),
      ("rules", Json.arr (comp.rules.map Rule.toJson)),
      ("concepts", Json.arr (comp.concepts.map fun (i : Nat) => Json.num i)),
      ("model", match comp.model with | some m => m.toJson | none => Json.null)]))]
  let body := Json.mkObj [
    ("certificate_version", Json.str "1.3"),
    ("tool_version", Json.str toolVersion),
    ("ontologies", Json.arr ontos),
    ("sources", sourcesJson c.ws.sources),
    ("mappings", Json.arr mappings),
    ("terms", Json.arr terms),
    ("scope", scopeJson),
    ("dependent_rules", Json.arr depRules),
    ("assumptions", assumptions),
    ("invalidation_conditions", Json.arr invConds),
    ("proofs", Json.arr proofs),
    ("fact_conflicts", Json.arr factConflicts),
    ("consistency", Json.arr consistency)]
  return body.setObjVal! "certificate_hash" (Json.str (computeCertHash body))

def runForCertificate (ws : Workspace) : IO Run := do
  let a ← analyze ws
  let review := reviewSchema a.ctx
  return {
    a, items := buildItems a ++ review.items, lang := .en,
    consistency := buildConsistencyProofs a, review,
    factConflicts := detectFactConflicts a }

def certificateScope (ws : Workspace) : IO Scope := do
  let (scopes, _) ← loadWorkspaceScopes ws.root ws
  match ws.ontos[0]? with
  | some o0 => return scopes.getD o0.name {}
  | none => return {}

def issueCertificate (ws : Workspace) : IO Json := do
  let r ← runForCertificate ws
  return buildCertificate r (← certificateScope ws)

private def strictNat (n : Lean.JsonNumber) : Except String Nat :=
  match jsonNat? n with
  | some k => return k
  | none => throw "number must be a non-negative integer"

def ruleFromJson (j : Json) : Except String Rule := do
  let kind := (jStr j "kind").getD ""
  let args := jArr j "args"
  let natAt (i : Nat) : Except String Nat :=
    match args[i]? with
    | some (.num n) => strictNat n
    | _ => throw s!"missing nat arg {i} for rule {kind}"
  let strAt (i : Nat) : Except String String :=
    match args[i]? with
    | some (.str s) => return s
    | _ => throw s!"missing string arg {i} for rule {kind}"
  let natListAt (i : Nat) : Except String (List Nat) :=
    match args[i]? with
    | some (.arr xs) => xs.toList.mapM fun x => match x with
      | .num n => strictNat n
      | _ => throw s!"non-nat in list arg {i}"
    | _ => throw s!"missing list arg {i} for rule {kind}"
  let strListAt (i : Nat) : Except String (List String) :=
    match args[i]? with
    | some (.arr xs) => xs.toList.mapM fun x => match x with
      | .str s => return s
      | _ => throw s!"non-string in list arg {i}"
    | _ => throw s!"missing string list arg {i} for rule {kind}"
  match kind with
  | "sub" => return .sub (← natAt 0) (← natAt 1)
  | "disj" => return .disj (← natAt 0) (← natAt 1)
  | "subProp" => return .subProp (← natAt 0) (← natAt 1)
  | "dom" => return .dom (← natAt 0) (← natAt 1)
  | "rng" => return .rng (← natAt 0) (← natAt 1)
  | "domAny" => return .domAny (← natAt 0) (← natListAt 1)
  | "rngAny" => return .rngAny (← natAt 0) (← natListAt 1)
  | "minCard" => return .minCard (← natAt 0) (← natAt 1) (← natAt 2)
  | "maxCard" => return .maxCard (← natAt 0) (← natAt 1) (← natAt 2)
  | "enum" => return .enum (← natAt 0) (← strListAt 1)
  | "key" => return .key (← natAt 0) (← natAt 1)
  | "irrefl" => return .irrefl (← natAt 0)
  | "defn" => return .defn (← natAt 0) (← natAt 1) (← natAt 2) (← strAt 3)
  | "unit" => return .unit (← natAt 0) (← strAt 1)
  | "sameUnit" => return .sameUnit (← natAt 0) (← natAt 1)
  | "overlap" => return .overlap (← natAt 0) (← natAt 1)
  | "isA" => return .isA (← natAt 0) (← natAt 1)
  | "notA" => return .notA (← natAt 0) (← natAt 1)
  | "edge" => return .edge (← natAt 0) (← natAt 1) (← natAt 2)
  | "attr" => return .attr (← natAt 0) (← natAt 1) (← strAt 2)
  | "someVal" => return .someVal (← natAt 0) (← natAt 1) (← natAt 2)
  | "allVal" => return .allVal (← natAt 0) (← natAt 1) (← natAt 2)
  | "inter" => return .inter (← natAt 0) (← natListAt 1)
  | "hasVal" => return .hasVal (← natAt 0) (← natAt 1) (← natAt 2)
  | "hasLit" => return .hasLit (← natAt 0) (← natAt 1) (← strAt 2)
  | "union" => return .union (← natAt 0) (← natListAt 1)
  | "comp" => return .comp (← natAt 0) (← natAt 1)
  | "inv" => return .inv (← natAt 0) (← natAt 1)
  | "trans" => return .trans (← natAt 0)
  | "symm" => return .symm (← natAt 0)
  | "someValRev" => return .someValRev (← natAt 0) (← natAt 1) (← natAt 2)
  | "allValRev" => return .allValRev (← natAt 0) (← natAt 1) (← natAt 2)
  | "hasValRev" => return .hasValRev (← natAt 0) (← natAt 1) (← natAt 2)
  | "hasLitRev" => return .hasLitRev (← natAt 0) (← natAt 1) (← strAt 2)
  | "minCardRev" => return .minCardRev (← natAt 0) (← natAt 1) (← natAt 2)
  | "func" => return .func (← natAt 0)
  | "maxCardRev" => return .maxCardRev (← natAt 0) (← natAt 1) (← natAt 2)
  | "oneOf" => return .oneOf (← natAt 0) (← natListAt 1)
  | "diffInd" => return .diffInd (← natAt 0) (← natAt 1)
  | "chain" => return .chain (← natAt 0) (← natAt 1) (← natAt 2)
  | "disjProp" => return .disjProp (← natAt 0) (← natAt 1)
  | "self" => return .self (← natAt 0) (← natAt 1)
  | "selfRev" => return .selfRev (← natAt 0) (← natAt 1)
  | "refl" => return .refl (← natAt 0)
  | other => throw s!"unknown rule kind '{other}'"

def claimFromJson (j : Json) : Except String Claim := do
  let kind := (jStr j "kind").getD ""
  let args := jArr j "args"
  let natAt (i : Nat) : Except String Nat :=
    match args[i]? with
    | some (.num n) => strictNat n
    | _ => throw s!"missing nat arg {i} for claim {kind}"
  match kind with
  | "sub" => return .sub (← natAt 0) (← natAt 1)
  | "disj" => return .disj (← natAt 0) (← natAt 1)
  | "empty" => return .empty (← natAt 0)
  | "incons" => return .incons
  | other =>
    if other.startsWith "prop:" then
      match PropRule.ofForm? (other.drop 5).toString (← (List.range args.size).mapM natAt) with
      | some r => return .prop r
      | none => throw s!"unknown property rule '{other}' with {args.size} terms"
    else throw s!"unknown claim kind '{other}'"

structure CertVerifyResult where
  valid : Bool
  errors : Array String := #[]
  checkedOntologies : Nat := 0
  checkedProofs : Nat := 0
  /-- False when `--workspace` was omitted, so the source folder was not rebuilt. -/
  sourceChecked : Bool := false
  deriving Inhabited, Repr

/-- Drop the `level` field of one proof entry. Only `proofs[].level` depends on
whether the Lean kernel ran; a `level` anywhere else is compared like any field. -/
def stripLevel : Json → Json
  | .obj kvs =>
    let pairs := kvs.foldl (init := (#[] : Array (String × Json))) fun acc k v =>
      if k == "level" then acc else acc.push (k, v)
    Json.mkObj pairs.toList
  | j => j

private def sameJson (a b : Json) : Bool :=
  canonicalJson a == canonicalJson b

/-- The same proof entry, apart from its `level`. -/
private def sameProof (a b : Json) : Bool :=
  canonicalJson (stripLevel a) == canonicalJson (stripLevel b)

/-- The top-level fields of a certificate apart from `certificate_hash`. -/
private def certKeys (j : Json) : Array String :=
  match j with
  | .obj kvs => (kvs.foldl (init := #[]) fun acc k _ => if k == "certificate_hash" then acc else acc.push k).qsort (· < ·)
  | _ => #[]

private def strField (j : Json) (k : String) : String :=
  (jStr j k).getD ""

/-- Identity of a field that may be stored as a string or as a non-negative integer. -/
private def idField (j : Json) (k : String) : String :=
  match j.getObjVal? k with
  | .ok (.str s) => s
  | .ok (.num n) => toString n
  | _ => ""

private def diffKeyed (label : String) (got exp : Array Json) (key : Json → String)
    (same : Json → Json → Bool := sameJson) : Array String := Id.run do
  let mut errs : Array String := #[]
  let mut seenGot : Std.HashSet String := {}
  for j in got do
    let k := key j
    if seenGot.contains k then
      errs := errs.push s!"{label} duplicate: {k}"
    seenGot := seenGot.insert k
  let mut seenExp : Std.HashSet String := {}
  for j in exp do
    let k := key j
    seenExp := seenExp.insert k
    match got.find? fun x => key x == k with
    | none => errs := errs.push s!"{label} missing: {k}"
    | some g =>
      if !same g j then
        errs := errs.push s!"{label} changed: {k}"
  for j in got do
    let k := key j
    if !seenExp.contains k then
      errs := errs.push s!"{label} added: {k}"
  if errs.isEmpty && got.map key != exp.map key then
    errs := errs.push s!"{label} order changed"
  return errs

/-- Compare entries that may share a key. Counts and bodies must agree, and the key order must agree. -/
private def diffBag (label : String) (got exp : Array Json) (key : Json → String) : Array String := Id.run do
  let mut gc : Std.HashMap String (Array String) := {}
  for j in got do
    let k := key j
    gc := gc.insert k ((gc.get? k).getD #[] |>.push (canonicalJson j))
  let mut ec : Std.HashMap String (Array String) := {}
  for j in exp do
    let k := key j
    ec := ec.insert k ((ec.get? k).getD #[] |>.push (canonicalJson j))
  let mut errs : Array String := #[]
  for (k, es0) in ec.toList do
    let gs := ((gc.get? k).getD #[]).qsort (· < ·)
    let es := es0.qsort (· < ·)
    if gs.size < es.size then
      for _ in [0:es.size - gs.size] do
        errs := errs.push s!"{label} missing: {k}"
    else if es.size < gs.size then
      errs := errs.push s!"{label} changed: {k}"
    else if gs != es then
      errs := errs.push s!"{label} changed: {k}"
  for (k, gs0) in gc.toList do
    if !ec.contains k then
      for _ in [0:gs0.size] do
        errs := errs.push s!"{label} added: {k}"
  if errs.isEmpty && got.map key != exp.map key then
    errs := errs.push s!"{label} order changed"
  return errs

private def diffStrings (label : String) (got exp : Array String) : Array String := Id.run do
  let mut errs : Array String := #[]
  let mut gc : Std.HashMap String Nat := {}
  for s in got do
    gc := gc.insert s ((gc.get? s).getD 0 + 1)
  let mut ec : Std.HashMap String Nat := {}
  for s in exp do
    ec := ec.insert s ((ec.get? s).getD 0 + 1)
  for (s, n) in ec.toList do
    let gn := (gc.get? s).getD 0
    if gn < n then
      for _ in [0:n - gn] do
        errs := errs.push s!"{label} missing: {s}"
  for (s, n) in gc.toList do
    let en := (ec.get? s).getD 0
    if en < n then
      for _ in [0:n - en] do
        errs := errs.push s!"{label} added: {s}"
  if errs.isEmpty && got != exp then
    errs := errs.push s!"{label} order changed"
  return errs

private def jsonStrsOf (j : Json) : Array String :=
  match j.getArr? with
  | .ok xs => xs.filterMap fun x => x.getStr?.toOption
  | .error _ => #[]

private def diffScope (got exp : Json) : Array String := Id.run do
  let mut errs : Array String := #[]
  for f in ["time_from", "time_until", "org", "project", "perspective", "source", "completeness", "unit"] do
    if !sameJson (got.getObjValD f) (exp.getObjValD f) then
      errs := errs.push s!"scope changed: {f}"
  return errs

/-- The top-level fields `diffCertificate` compares one by one. -/
private def certFieldsCompared : List String :=
  ["certificate_version", "tool_version", "ontologies", "sources", "mappings", "terms", "scope", "assumptions",
   "dependent_rules", "invalidation_conditions", "proofs", "fact_conflicts", "consistency"]

/-- Name every file whose bytes are not the ones the certificate (`got`) was
made from, as the folder (`exp`) holds them now. -/
def diffSources (got exp : Json) : Array String := Id.run do
  let short (h : String) := (h.take 12).toString
  let changes := Preserve.sourceChanges (fingerprintsOf got) (fingerprintsOf exp)
  let mut errs : Array String := #[]
  for ch in changes do
    errs := errs.push <| match ch with
      | .changed f was now => s!"source changed: {f} (sha256 {short was} -> {short now})"
      | .removed f _ => s!"source missing: {f}"
      | .added f _ => s!"source added: {f}"
  if errs.isEmpty && !sameJson got exp then
    errs := errs.push "sources changed: sizes, forms or statement counts differ from the files"
  return errs

private def diffCertificate (got exp : Json) : Array String := Id.run do
  let mut errs : Array String := #[]
  -- every top-level field: one the rebuilt certificate lacks is a forgery, even if
  -- the hash was recomputed over it
  let gk := certKeys got
  let ek := certKeys exp
  for k in gk do
    if !ek.contains k then errs := errs.push s!"field added: {k}"
  for k in ek do
    if !gk.contains k then errs := errs.push s!"field missing: {k}"
    else if !certFieldsCompared.contains k && !sameJson (got.getObjValD k) (exp.getObjValD k) then
      errs := errs.push s!"field changed: {k}"
  if strField got "certificate_version" != strField exp "certificate_version" then
    errs := errs.push "certificate_version changed"
  if strField got "tool_version" != strField exp "tool_version" then
    errs := errs.push "tool_version changed"
  errs := errs ++ diffKeyed "ontology" (jArr got "ontologies") (jArr exp "ontologies") (strField · "name")
  errs := errs ++ diffSources (got.getObjValD "sources") (exp.getObjValD "sources")
  errs := errs ++ diffKeyed "mapping" (jArr got "mappings") (jArr exp "mappings")
    fun m => s!"{strField m "source"} -> {strField m "target"}"
  errs := errs ++ diffKeyed "term" (jArr got "terms") (jArr exp "terms") (idField · "id")
  errs := errs ++ diffScope (got.getObjValD "scope") (exp.getObjValD "scope")
  errs := errs ++ diffStrings "assumption" (jsonStrsOf (got.getObjValD "assumptions")) (jsonStrsOf (exp.getObjValD "assumptions"))
  errs := errs ++ diffBag "dependent rule" (jArr got "dependent_rules") (jArr exp "dependent_rules")
    fun r => s!"{strField r "from"}: {strField r "rule_lean"}"
  errs := errs ++ diffKeyed "invalidation condition" (jArr got "invalidation_conditions") (jArr exp "invalidation_conditions")
    fun r => s!"{strField r "kind"}:{strField r "ontology"}"
  errs := errs ++ diffKeyed "proof" (jArr got "proofs") (jArr exp "proofs") (strField · "item_id") sameProof
  errs := errs ++ diffKeyed "fact conflict" (jArr got "fact_conflicts") (jArr exp "fact_conflicts") (strField · "id")
  errs := errs ++ diffKeyed "consistency witness" (jArr got "consistency") (jArr exp "consistency")
    fun r => s!"{strField r "target"}/{strField r "kind"}"
  return errs

private def knownVerdict (v : String) : Bool :=
  v == "proved" || v == "refuted" || v == "undecided"

private def natArray (j : Json) (k : String) : Except String (Array Nat) := do
  let xs := jArr j k
  xs.mapM fun x => match x with
    | .num n => strictNat n
    | _ => throw s!"{k} contains a non-integer"

private def strArray (j : Json) (k : String) : Array String :=
  (jArr j k).filterMap fun x => x.getStr?.toOption

private def rulesOf (j : Json) : Except String (List Rule) := do
  let mut rs : List Rule := []
  for rj in jArr j "rules" do
    rs := rs ++ [← ruleFromJson rj]
  return rs

private def proofOf (j : Json) : Except String (Option Proof) :=
  match j.getObjVal? "proof" with
  | .error _ => return none
  | .ok .null => return none
  | .ok v => return some (← proofFromJson v)

/-- Rules a certificate entry may use: the workspace's own rules (ontologies,
layers, decisions) and consistency components for every entry, plus, per entry id,
the rules the rebuilt run gave that one item or fact conflict. An assumption one
item makes (a candidate mapping it refutes) is not allowed in another. -/
structure Allowed where
  shared : Std.HashSet Rule := {}
  perEntry : Std.HashMap String (Std.HashSet Rule) := {}

def Allowed.contains (a : Allowed) (entry : String) (r : Rule) : Bool :=
  a.shared.contains r || ((a.perEntry.get? entry).map (·.contains r)).getD false

private def allowedOf (r : Run) : Allowed := Id.run do
  let mut s : Std.HashSet Rule := {}
  for o in r.a.ctx.ws.ontos do
    for rr in o.rules do
      s := s.insert rr.rule
  for cp in r.consistency do
    for comp in cp.components do
      for rule in comp.rules do
        s := s.insert rule
  let mut per : Std.HashMap String (Std.HashSet Rule) := {}
  for it in r.items do
    let k := s!"proof {it.id}"
    per := per.insert k (it.rules.foldl (fun acc rr => acc.insert rr.rule) (per.getD k {}))
  for fc in r.factConflicts do
    let k := s!"fact conflict {fc.id}"
    per := per.insert k (fc.rules.foldl (fun acc rr => acc.insert rr.rule) (per.getD k {}))
  return { shared := s, perEntry := per }

private def checkRulesAllowed (label : String) (rules : List Rule) (locals : Array Nat)
    (allowed : Allowed) : Array String := Id.run do
  let mut errs : Array String := #[]
  let arr := rules.toArray
  for i in [0:arr.size] do
    if !locals.contains i && !allowed.contains label arr[i]! then
      errs := errs.push s!"{label}: rule {i} is not an allowed workspace rule"
  return errs

private def checkProvedEntry (label : String) (pj : Json) (allowed? : Option Allowed) : Array String := Id.run do
  let mut errs : Array String := #[]
  match claimFromJson (pj.getObjValD "claim") with
  | .error e => return #[s!"{label}: invalid claim JSON: {e}"]
  | .ok claim =>
    match rulesOf pj with
    | .error e => return #[s!"{label}: invalid rule JSON: {e}"]
    | .ok rules =>
      match proofOf pj with
      | .error e => return #[s!"{label}: invalid proof JSON: {e}"]
      | .ok pf? =>
        let depth := match (jArr pj "proof_depth").isEmpty, pj.getObjVal? "proof_depth" with
          | _, .ok (.num n) => (jsonNat? n).getD witnessDepth
          | _, _ => witnessDepth
        if !acceptCertEntry rules claim pf? depth then
          errs := errs.push s!"{label}: proof was not accepted"
        if let some allowed := allowed? then
          match natArray pj "local_assumptions" with
          | .error e => errs := errs.push s!"{label}: {e}"
          | .ok locals =>
            errs := errs ++ checkRulesAllowed label rules locals allowed
        return errs

private def checkConsistency (j : Json) : Array String := Id.run do
  let mut errs : Array String := #[]
  let mut n := 0
  for cp in jArr j "consistency" do
    let name := s!"{strField cp "target"}/{strField cp "kind"}"
    match cp.getObjVal? "components" with
    | .ok (.arr comps) =>
      for comp in comps do
        n := n + 1
        match comp.getObjVal? "model" with
        | .ok .null | .error _ => pure ()
        | .ok mv =>
          match finModelFromJson mv, rulesOf comp with
          | .ok m, .ok rs =>
            if !m.checkAll rs then
              errs := errs.push s!"consistency witness {name}: model breaks a rule"
          | .error e, _ => errs := errs.push s!"consistency witness {name}: {e}"
          | _, .error e => errs := errs.push s!"consistency witness {name}: {e}"
    | _ => errs := errs.push s!"consistency witness {name}: missing components"
  return errs

/-- Recheck a proof entry's minimality: `"proved"` needs a proved claim and one
model per rule, in order, each meeting every other rule and breaking the claim
(`minimalCheck`, so `minimal_of_check`: no proper subset of the rules entails the
claim). A changed model or an added rule fails the check. -/
def checkMinimality (label : String) (pj : Json) : Array String := Id.run do
  match pj.getObjVal? "minimality" with
  | .error _ => return #[s!"{label}: missing minimality"]
  | .ok (.str "unchecked") => return #[]
  | .ok (.str "proved") =>
    if strField pj "verdict" != "proved" then
      return #[s!"{label}: minimality proved for a claim that is not proved"]
    match claimFromJson (pj.getObjValD "claim"), rulesOf pj with
    | .ok claim, .ok rules =>
      let ms := (jArr pj "minimality_models").toList.mapM fun j => finModelFromJson j
      match ms with
      | .error e => return #[s!"{label}: invalid minimality model: {e}"]
      | .ok ms =>
        if minimalCheck rules claim ms then return #[]
        else return #[s!"{label}: minimality witness rejected (a model does not meet the other rules and break the claim, or the models do not match the rules)"]
    | .error e, _ => return #[s!"{label}: invalid claim JSON: {e}"]
    | _, .error e => return #[s!"{label}: invalid rule JSON: {e}"]
  | .ok _ => return #[s!"{label}: minimality must be \"proved\" or \"unchecked\""]

def verifyCertificate (cert : Json) (ws? : Option Workspace := none) : IO CertVerifyResult := do
  let mut errs : Array String := #[]
  let some recordedHash := jStr cert "certificate_hash"
    | return { valid := false, errors := #["missing certificate_hash"], sourceChecked := ws?.isSome }
  let expectedHash := computeCertHash cert
  if recordedHash != expectedHash then
    errs := errs.push s!"certificate tampered: recorded hash {recordedHash} != recomputed hash {expectedHash}"
  for p in nonIntegerPaths cert do
    errs := errs.push s!"non-integer number at {p}"
  let mut allowed? : Option Allowed := none
  let mut checkedOntos := 0
  if let some ws := ws? then
    let expected ← issueCertificate ws
    checkedOntos := ws.ontos.size
    errs := errs ++ diffCertificate cert expected
    let r ← runForCertificate ws
    allowed? := some (allowedOf r)
  let mut checkedProofs := 0
  for pj in jArr cert "proofs" do
    let itemId := strField pj "item_id"
    let verdict := strField pj "verdict"
    if !knownVerdict verdict then
      errs := errs.push s!"proof {itemId}: unknown verdict '{verdict}'"
    else if verdict == "proved" then
      checkedProofs := checkedProofs + 1
      errs := errs ++ checkProvedEntry s!"proof {itemId}" pj allowed?
    errs := errs ++ checkMinimality s!"proof {itemId}" pj
  for fc in jArr cert "fact_conflicts" do
    let id := strField fc "id"
    if (fc.getObjVal? "proof").isOk == false then
      errs := errs.push s!"fact conflict {id}: missing proof"
    else if (fc.getObjVal? "rules").isOk == false then
      errs := errs.push s!"fact conflict {id}: missing rules"
    else if (fc.getObjVal? "claim").isOk == false then
      errs := errs.push s!"fact conflict {id}: missing claim"
    else
      match claimFromJson (fc.getObjValD "claim") with
      | .error e => errs := errs.push s!"fact conflict {id}: {e}"
      | .ok _ =>
        errs := errs ++ checkProvedEntry s!"fact conflict {id}" fc allowed?
  errs := errs ++ checkConsistency cert
  return {
    valid := errs.isEmpty, errors := errs, checkedOntologies := checkedOntos,
    checkedProofs := checkedProofs, sourceChecked := ws?.isSome }

end MetaOntology
