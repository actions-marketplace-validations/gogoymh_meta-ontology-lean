import MetaOntology.Read.Types

/-!
# GraphQL SDL reader

Reads GraphQL Schema Definition Language (`.graphql`, `.gql`) directly in core Lean:
- `type Name { ... }` / `interface Name { ... }` -> class (`kind := .cls`)
- `type Child implements Parent1 & Parent2 { ... }` -> `Rule.sub Child Parent`
- `field: TargetType` -> property (`<Type>.<field>`, `Rule.dom`, `Rule.rng` for object types)
- non-null `!` -> `Rule.minCard 1`
- non-list scalar/object field -> `Rule.maxCard 1`
- `enum Name { A B C }` -> `Rule.enum` on fields typed with that enum
- `union U = A | B` -> `Rule.sub A U`, `Rule.sub B U`, `Rule.union U [A, B]`
- `ID!` field named `id` or annotated `@key` -> `Rule.key`

Unsupported GraphQL constructs (`directive`, `input`, `scalar`, `extend`,
`schema`, field arguments) are recorded in `Onto.unread` rather than silently dropped.
-/

namespace MetaOntology

namespace GraphqlSdl

def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == ','
def isIdentChar (c : Char) : Bool := c.isAlphanum || c == '_'

/-- Tokenize GraphQL SDL, skipping `# ...` comments and `""" ... """` descriptions. -/
def tokenize (text : String) : Array String := Id.run do
  let cs := text.toList.toArray
  let mut i := 0
  if cs.size > 0 && cs[0]! == '\uFEFF' then i := 1
  let mut out : Array String := #[]
  while i < cs.size do
    let c := cs[i]!
    if isWs c then
      i := i + 1
    else if c == '#' then
      while i < cs.size && cs[i]! != '\n' do i := i + 1
    else if c == '"' && i + 2 < cs.size && cs[i+1]! == '"' && cs[i+2]! == '"' then
      i := i + 3
      while i + 2 < cs.size && !(cs[i]! == '"' && cs[i+1]! == '"' && cs[i+2]! == '"') do i := i + 1
      i := if i + 2 < cs.size then i + 3 else cs.size
    else if c == '"' then
      i := i + 1
      while i < cs.size && cs[i]! != '"' do
        if cs[i]! == '\\' && i + 1 < cs.size then i := i + 2 else i := i + 1
      if i < cs.size then i := i + 1
    else if isIdentChar c then
      let mut buf := ""
      while i < cs.size && isIdentChar cs[i]! do
        buf := buf.push cs[i]!; i := i + 1
      out := out.push buf
    else
      out := out.push (String.singleton c)
      i := i + 1
  return out

/-- Content-based detector: true when text looks like GraphQL SDL. -/
def isGraphqlSdl (text : String) : Bool :=
  let toks := tokenize text
  if toks.size < 4 then false
  else
    let k0 := toks[0]!
    let hasTop := k0 == "type" || k0 == "interface" || k0 == "enum" || k0 == "union" ||
                  k0 == "input" || k0 == "scalar" || k0 == "schema" || k0 == "directive"
    let hasBraceOrEq := toks.contains "{" || toks.contains "="
    hasTop && hasBraceOrEq

def isBuiltinScalar (t : String) : Bool :=
  t == "String" || t == "Int" || t == "Float" || t == "Boolean" || t == "ID"

/-- Parse a GraphQL SDL document into an `Onto`. -/
def readGraphqlSdl (sig0 : Sig) (ontoName text fileName : String) : Sig × Onto := Id.run do
  let toks := tokenize text
  let base := s!"urn:graphql:{ontoName}:"
  let mut sig := sig0
  let mut terms : Array Nat := #[]
  let mut rules : Array RuleRec := #[]
  let mut unread : Array String := #[]
  let mut enums : Std.HashMap String (List String) := {}
  let mut declaredTypes : Std.HashSet String := {}
  let mut customScalars : Std.HashSet String := {}
  let mut parsedFields : Array (String × String × String × Bool × Bool × Bool) := #[]

  let addTerm (g : Sig) (ts : Array Nat) (name : String) (kind : Kind) : Sig × Array Nat × Nat :=
    let (g1, id) := g.termId (base ++ name) ontoName name
    let g2 := g1.setTerm id fun t => { t with onto := ontoName, kind := kind }
    let ts' := if ts.contains id then ts else ts.push id
    (g2, ts', id)

  let mut i := 0
  while i < toks.size do
    let kw := toks[i]!
    if kw == "type" || kw == "interface" then
      i := i + 1
      if i >= toks.size then break
      let tname := toks[i]!; i := i + 1
      declaredTypes := declaredTypes.insert tname
      let (g', ts', tid) := addTerm sig terms tname .cls
      sig := g'; terms := ts'
      -- optional `implements A & B`
      if i < toks.size && toks[i]! == "implements" then
        i := i + 1
        while i < toks.size && toks[i]! != "{" && toks[i]! != "@" do
          let tok := toks[i]!
          if tok != "&" then
            declaredTypes := declaredTypes.insert tok
            let (g1, ts1, pid) := addTerm sig terms tok .cls
            sig := g1; terms := ts1
            rules := rules.push ⟨.sub tid pid, ontoName⟩
          i := i + 1
      -- skip type-level directives like `@key(fields: ...)`
      while i < toks.size && toks[i]! != "{" do
        if toks[i]! == "@" && i + 1 < toks.size then
          unread := unread.push s!"{fileName}: type directive @{toks[i+1]!} on {tname}"
        i := i + 1
      if i < toks.size && toks[i]! == "{" then
        i := i + 1
        while i < toks.size && toks[i]! != "}" do
          let fname := toks[i]!; i := i + 1
          -- skip optional field arguments `(arg: Type)` and record as unread
          if i < toks.size && toks[i]! == "(" then
            unread := unread.push s!"{fileName}: field arguments on {tname}.{fname}"
            let mut depth := 1; i := i + 1
            while i < toks.size && depth > 0 do
              if toks[i]! == "(" then depth := depth + 1
              else if toks[i]! == ")" then depth := depth - 1
              i := i + 1
          if i < toks.size && toks[i]! == ":" then
            i := i + 1
            let mut isList := false
            if i < toks.size && toks[i]! == "[" then
              isList := true; i := i + 1
            let targetType := if i < toks.size then toks[i]! else "String"
            if i < toks.size then i := i + 1
            if i < toks.size && toks[i]! == "!" then i := i + 1
            if isList && i < toks.size && toks[i]! == "]" then i := i + 1
            let mut nonNull := false
            if i < toks.size && toks[i]! == "!" then
              nonNull := true; i := i + 1
            let mut hasKeyDir := false
            while i < toks.size && toks[i]! == "@" do
              i := i + 1
              if i < toks.size then
                let dname := toks[i]!; i := i + 1
                if dname == "key" || dname == "unique" then hasKeyDir := true
                else unread := unread.push s!"{fileName}: field directive @{dname} on {tname}.{fname}"
                if i < toks.size && toks[i]! == "(" then
                  let mut depth := 1; i := i + 1
                  while i < toks.size && depth > 0 do
                    if toks[i]! == "(" then depth := depth + 1
                    else if toks[i]! == ")" then depth := depth - 1
                    i := i + 1
            parsedFields := parsedFields.push (tname, fname, targetType, isList, nonNull, hasKeyDir)
        if i < toks.size && toks[i]! == "}" then i := i + 1
    else if kw == "enum" then
      i := i + 1
      if i >= toks.size then break
      let ename := toks[i]!; i := i + 1
      let mut vals : List String := []
      if i < toks.size && toks[i]! == "{" then
        i := i + 1
        while i < toks.size && toks[i]! != "}" do
          vals := vals ++ [toks[i]!]
          i := i + 1
        if i < toks.size && toks[i]! == "}" then i := i + 1
      enums := enums.insert ename vals
    else if kw == "union" then
      i := i + 1
      if i >= toks.size then break
      let uname := toks[i]!; i := i + 1
      declaredTypes := declaredTypes.insert uname
      let (g', ts', uid) := addTerm sig terms uname .cls
      sig := g'; terms := ts'
      if i < toks.size && toks[i]! == "=" then i := i + 1
      let mut members : List Nat := []
      while i < toks.size do
        let t := toks[i]!
        if t == "type" || t == "interface" || t == "enum" || t == "union" ||
           t == "input" || t == "scalar" || t == "directive" || t == "schema" then break
        if t != "|" then
          declaredTypes := declaredTypes.insert t
          let (g1, ts1, mid) := addTerm sig terms t .cls
          sig := g1; terms := ts1
          rules := rules.push ⟨.sub mid uid, ontoName⟩
          members := members ++ [mid]
        i := i + 1
      if !members.isEmpty then
        rules := rules.push ⟨.union uid members, ontoName⟩
    else if kw == "scalar" then
      i := i + 1
      if i < toks.size then
        let sname := toks[i]!; i := i + 1
        customScalars := customScalars.insert sname
        unread := unread.push s!"{fileName}: custom scalar {sname}"
    else if kw == "input" || kw == "directive" || kw == "schema" || kw == "extend" then
      let kindWord := kw
      i := i + 1
      let label := if i < toks.size then toks[i]! else ""
      unread := unread.push s!"{fileName}: unsupported GraphQL {kindWord} {label}"
      -- skip to matching brace or next top-level keyword
      let mut depth := 0
      while i < toks.size do
        let t := toks[i]!
        if t == "{" then depth := depth + 1; i := i + 1
        else if t == "}" then
          if depth > 0 then depth := depth - 1
          i := i + 1
          if depth == 0 then break
        else if depth == 0 && (t == "type" || t == "interface" || t == "enum" || t == "union" ||
                               t == "input" || t == "scalar" || t == "directive" || t == "schema") then
          break
        else i := i + 1
    else
      i := i + 1

  -- Materialize field properties and constraints
  for (tname, fname, targetType, isList, nonNull, hasKeyDir) in parsedFields do
    let (g0, ts0, clsId) := addTerm sig terms tname .cls
    sig := g0; terms := ts0
    let isObj := declaredTypes.contains targetType && !isBuiltinScalar targetType && !customScalars.contains targetType
    let propKind : Kind := if isObj then .prop else .data
    let propName := s!"{tname}.{fname}"
    let (g1, ts1, propId) := addTerm sig terms propName propKind
    sig := g1; terms := ts1
    rules := rules.push ⟨.dom propId clsId, ontoName⟩
    if isObj then
      let (g2, ts2, tgtId) := addTerm sig terms targetType .cls
      sig := g2; terms := ts2
      rules := rules.push ⟨.rng propId tgtId, ontoName⟩
    if let some evs := enums.get? targetType then
      rules := rules.push ⟨.enum propId evs, ontoName⟩
    if nonNull then
      rules := rules.push ⟨.minCard clsId propId 1, ontoName⟩
    if !isList then
      rules := rules.push ⟨.maxCard clsId propId 1, ontoName⟩
    if hasKeyDir || (targetType == "ID" && nonNull) then
      rules := rules.push ⟨.key clsId propId, ontoName⟩

  let onto : Onto := {
    name := ontoName,
    style := "graphql_sdl",
    files := #[fileName],
    terms := terms,
    rules := rules,
    unread := unread
  }
  return (sig, onto)

end GraphqlSdl

def isGraphqlSdl := GraphqlSdl.isGraphqlSdl
def readGraphqlSdl := GraphqlSdl.readGraphqlSdl

end MetaOntology
