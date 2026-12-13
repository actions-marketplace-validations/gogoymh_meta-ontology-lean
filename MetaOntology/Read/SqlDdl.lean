import MetaOntology.Read.Types

/-!
# SQL DDL reader

Reads SQL DDL (`.sql`) directly in core Lean:
- `CREATE TABLE` -> class (`kind := .cls`)
- columns -> properties (`<Table>.<Column>`, `dom`)
- `PRIMARY KEY` / `UNIQUE` -> `Rule.key` (and `minCard 1` for `PRIMARY KEY`)
- `FOREIGN KEY ... REFERENCES` / inline `REFERENCES` -> `Rule.rng` (`kind := .prop`)
- `NOT NULL` -> `Rule.minCard 1`
- `CHECK (col IN (...))` / `ENUM(...)` / `CREATE TYPE ... AS ENUM (...)` -> `Rule.enum`

Unparsed constraints (e.g. arbitrary `CHECK` predicates, composite keys,
triggers, views) are recorded in `Onto.unread` rather than dropped silently.
-/

namespace MetaOntology

namespace SqlDdl

inductive Tok where
  | lparen
  | rparen
  | comma
  | semi
  | dot
  | str (s : String)
  | ident (raw : String) (quoted : Bool)
  | sym (s : String)
  deriving Repr, BEq, Inhabited

def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'
def isIdentChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '$'

/-- Tokenize SQL text, stripping `-- ...` and `/* ... */` comments. -/
def tokenize (text : String) : Array Tok := Id.run do
  let cs := text.toList.toArray
  let mut i := 0
  if cs.size > 0 && cs[0]! == '\uFEFF' then i := 1
  let mut out : Array Tok := #[]
  while i < cs.size do
    let c := cs[i]!
    if isWs c then
      i := i + 1
    else if c == '-' && i + 1 < cs.size && cs[i + 1]! == '-' then
      while i < cs.size && cs[i]! != '\n' do i := i + 1
    else if c == '/' && i + 1 < cs.size && cs[i + 1]! == '*' then
      i := i + 2
      while i + 1 < cs.size && !(cs[i]! == '*' && cs[i + 1]! == '/') do i := i + 1
      i := if i + 1 < cs.size then i + 2 else cs.size
    else if c == '(' then out := out.push .lparen; i := i + 1
    else if c == ')' then out := out.push .rparen; i := i + 1
    else if c == ',' then out := out.push .comma; i := i + 1
    else if c == ';' then out := out.push .semi; i := i + 1
    else if c == '.' then out := out.push .dot; i := i + 1
    else if c == '\'' then
      i := i + 1
      let mut buf := ""
      while i < cs.size do
        if cs[i]! == '\'' then
          if i + 1 < cs.size && cs[i + 1]! == '\'' then
            buf := buf.push '\''; i := i + 2
          else
            i := i + 1; break
        else
          buf := buf.push cs[i]!; i := i + 1
      out := out.push (.str buf)
    else if c == '"' || c == '`' || c == '[' then
      let close := if c == '[' then ']' else c
      i := i + 1
      let mut buf := ""
      while i < cs.size && cs[i]! != close do
        buf := buf.push cs[i]!; i := i + 1
      if i < cs.size then i := i + 1
      out := out.push (.ident buf true)
    else if isIdentChar c then
      let mut buf := ""
      while i < cs.size && isIdentChar cs[i]! do
        buf := buf.push cs[i]!; i := i + 1
      out := out.push (.ident buf false)
    else
      out := out.push (.sym (String.singleton c)); i := i + 1
  return out

def isKw (t : Tok) (kw : String) : Bool :=
  match t with
  | .ident raw false => raw.toUpper == kw
  | _ => false

def identVal? : Tok → Option String
  | .ident raw _ => some raw
  | _ => none

def litVal? : Tok → Option String
  | .str s => some s
  | .ident raw false => some raw
  | _ => none

/-- Split a token array into semicolon-delimited statements. -/
def splitStatements (toks : Array Tok) : Array (Array Tok) := Id.run do
  let mut out : Array (Array Tok) := #[]
  let mut cur : Array Tok := #[]
  let mut depth : Nat := 0
  for t in toks do
    if t == .lparen then depth := depth + 1; cur := cur.push t
    else if t == .rparen then depth := depth - 1; cur := cur.push t
    else if t == .semi && depth == 0 then
      if !cur.isEmpty then out := out.push cur
      cur := #[]
    else cur := cur.push t
  if !cur.isEmpty then out := out.push cur
  return out

/-- Content-based check: does `text` look like SQL DDL? -/
def isSqlDdl (text : String) : Bool :=
  let toks := tokenize text
  if toks.isEmpty then false
  else
    let startsWithDdl :=
      isKw toks[0]! "CREATE" || isKw toks[0]! "ALTER" || isKw toks[0]! "DROP" || isKw toks[0]! "SET"
    if !startsWithDdl then false
    else
      let stmts := splitStatements toks
      stmts.any fun st =>
        let hasCreate := st.size ≥ 2 && isKw st[0]! "CREATE"
        let hasTable := (List.range st.size).any fun k => isKw st[k]! "TABLE"
        let hasEnumType := (List.range st.size).any fun k => isKw st[k]! "TYPE"
        (hasCreate && (hasTable || hasEnumType)) ||
        (st.size ≥ 2 && isKw st[0]! "ALTER" && isKw st[1]! "TABLE")

/-- Parse a possibly schema-qualified identifier (`public.users` -> `users`), returning `(name, nextPos)`. -/
def parseTableName (toks : Array Tok) (pos : Nat) : Option (String × Nat) :=
  match toks[pos]? with
  | some (.ident n _) =>
    if toks[pos + 1]? == some .dot then
      match toks[pos + 2]? with
      | some (.ident n2 _) => some (n2, pos + 3)
      | _ => some (n, pos + 1)
    else some (n, pos + 1)
  | _ => none

/-- Extract the balanced parenthesized token slice starting at `pos` (where `toks[pos] == .lparen`).
Returns `(innerTokens, nextPosAfterRparen)`. -/
def parseParenGroup (toks : Array Tok) (pos : Nat) : Option (Array Tok × Nat) := Id.run do
  if toks[pos]? != some .lparen then return none
  let mut i := pos + 1
  let mut depth : Nat := 1
  let mut inner : Array Tok := #[]
  while i < toks.size && depth > 0 do
    let t := toks[i]!
    if t == .lparen then depth := depth + 1; inner := inner.push t
    else if t == .rparen then
      depth := depth - 1
      if depth > 0 then inner := inner.push t
    else inner := inner.push t
    i := i + 1
  if depth != 0 then return none
  return some (inner, i)

/-- Split tokens at top-level commas (depth 0). -/
def splitTopCommas (toks : Array Tok) : Array (Array Tok) := Id.run do
  let mut out : Array (Array Tok) := #[]
  let mut cur : Array Tok := #[]
  let mut depth : Nat := 0
  for t in toks do
    if t == .lparen then depth := depth + 1; cur := cur.push t
    else if t == .rparen then depth := depth - 1; cur := cur.push t
    else if t == .comma && depth == 0 then
      if !cur.isEmpty then out := out.push cur
      cur := #[]
    else cur := cur.push t
  if !cur.isEmpty then out := out.push cur
  return out

/-- Parse a list of string/number literals inside parentheses: `('a', 'b', 'c')`. -/
def parseValueList (inner : Array Tok) : Option (List String) := Id.run do
  let parts := splitTopCommas inner
  if parts.isEmpty then return none
  let mut vals : List String := []
  for p in parts do
    if p.size == 1 then
      match litVal? p[0]! with
      | some v => vals := vals ++ [v]
      | none => return none
    else return none
  return some vals

/-- Try to parse `CHECK (col IN ('a', 'b', ...))` from the tokens inside `CHECK (...)`. -/
def parseCheckIn (inner : Array Tok) : Option (String × List String) := Id.run do
  -- Strip redundant outer parens: `((col IN (...)))`
  let mut ts := inner
  while ts.size ≥ 2 && ts[0]! == .lparen && ts[ts.size - 1]! == .rparen do
    match parseParenGroup ts 0 with
    | some (unwrapped, next) =>
      if next == ts.size then ts := unwrapped else break
    | none => break
  if ts.size < 3 then return none
  let some col := identVal? ts[0]! | return none
  if !isKw ts[1]! "IN" then return none
  match parseParenGroup ts 2 with
  | some (valToks, next) =>
    if next != ts.size then return none
    match parseValueList valToks with
    | some vals => return some (col, vals)
    | none => return none
  | none => return none

structure ColDef where
  name : String
  typeName : String := ""
  notNull : Bool := false
  isKey : Bool := false
  refTable : Option String := none
  enumVals : Option (List String) := none
  deriving Inhabited

structure TableDef where
  name : String
  cols : Array ColDef := #[]
  pks : Array String := #[]
  uniques : Array String := #[]
  fks : Array (String × String) := #[] -- (col, targetTable)
  enums : Array (String × List String) := #[]
  unread : Array String := #[]
  deriving Inhabited

/-- Parse a parenthesized column name list: `(col1, col2, ...)`. -/
def parseColList (inner : Array Tok) : Array String :=
  (splitTopCommas inner).filterMap fun part =>
    part[0]?.bind identVal?

/-- Parse one table-body item (either a table constraint or a column definition). -/
def parseTableItem (tbl : TableDef) (enumTypes : Std.HashMap String (List String)) (item : Array Tok) : TableDef := Id.run do
  if item.isEmpty then return tbl
  let mut tbl := tbl
  let mut i := 0
  -- Optional `CONSTRAINT <name>`
  let mut isConstraint := false
  if isKw item[0]! "CONSTRAINT" then
    isConstraint := true
    i := if item.size ≥ 2 then 2 else 1
  if i ≥ item.size then return tbl
  -- Table-level constraints
  if isKw item[i]! "PRIMARY" && i + 1 < item.size && isKw item[i + 1]! "KEY" then
    match parseParenGroup item (i + 2) with
    | some (inner, _) =>
      let cols := parseColList inner
      if cols.size == 1 then tbl := { tbl with pks := tbl.pks.push cols[0]! }
      else if cols.size > 1 then
        tbl := { tbl with unread := tbl.unread.push s!"{tbl.name}: composite PRIMARY KEY ({", ".intercalate cols.toList})" }
    | none => tbl := { tbl with unread := tbl.unread.push s!"{tbl.name}: unparsed PRIMARY KEY" }
    return tbl
  if isKw item[i]! "UNIQUE" then
    let mut j := i + 1
    if j < item.size && (isKw item[j]! "KEY" || isKw item[j]! "INDEX") then j := j + 1
    if j < item.size && item[j]! != .lparen then
      -- optional index name before `(`
      if j + 1 < item.size && item[j + 1]! == .lparen then j := j + 1
    match parseParenGroup item j with
    | some (inner, _) =>
      let cols := parseColList inner
      if cols.size == 1 then tbl := { tbl with uniques := tbl.uniques.push cols[0]! }
      else if cols.size > 1 then
        tbl := { tbl with unread := tbl.unread.push s!"{tbl.name}: composite UNIQUE ({", ".intercalate cols.toList})" }
    | none => tbl := { tbl with unread := tbl.unread.push s!"{tbl.name}: unparsed UNIQUE" }
    return tbl
  if isKw item[i]! "FOREIGN" && i + 1 < item.size && isKw item[i + 1]! "KEY" then
    match parseParenGroup item (i + 2) with
    | some (colInner, afterCols) =>
      let cols := parseColList colInner
      if afterCols < item.size && isKw item[afterCols]! "REFERENCES" then
        match parseTableName item (afterCols + 1) with
        | some (refTbl, _) =>
          if cols.size == 1 then
            tbl := { tbl with fks := tbl.fks.push (cols[0]!, refTbl) }
          else if cols.size > 1 then
            tbl := { tbl with unread := tbl.unread.push s!"{tbl.name}: composite FOREIGN KEY ({", ".intercalate cols.toList}) REFERENCES {refTbl}" }
        | none => tbl := { tbl with unread := tbl.unread.push s!"{tbl.name}: unparsed FOREIGN KEY REFERENCES" }
      else tbl := { tbl with unread := tbl.unread.push s!"{tbl.name}: FOREIGN KEY without REFERENCES" }
    | none => tbl := { tbl with unread := tbl.unread.push s!"{tbl.name}: unparsed FOREIGN KEY" }
    return tbl
  if isKw item[i]! "CHECK" then
    match parseParenGroup item (i + 1) with
    | some (inner, _) =>
      match parseCheckIn inner with
      | some (col, vals) => tbl := { tbl with enums := tbl.enums.push (col, vals) }
      | none => tbl := { tbl with unread := tbl.unread.push s!"{tbl.name}: unsupported CHECK constraint" }
    | none => tbl := { tbl with unread := tbl.unread.push s!"{tbl.name}: unparsed CHECK constraint" }
    return tbl
  if isKw item[i]! "INDEX" || isKw item[i]! "KEY" || isKw item[i]! "FULLTEXT" || isKw item[i]! "SPATIAL" then
    -- MySQL inline index definition: storage-only
    return tbl
  if isConstraint then
    tbl := { tbl with unread := tbl.unread.push s!"{tbl.name}: unsupported table constraint" }
    return tbl
  -- Column definition: `<colName> <type> [constraints...]`
  let some colName := identVal? item[i]! | return tbl
  let mut col : ColDef := { name := colName }
  let mut j := i + 1
  if j < item.size then
    if isKw item[j]! "ENUM" then
      col := { col with typeName := "ENUM" }
      match parseParenGroup item (j + 1) with
      | some (inner, afterEnum) =>
        if let some vals := parseValueList inner then
          col := { col with enumVals := some vals }
        j := afterEnum
      | none => j := j + 1
    else if let some tn := identVal? item[j]! then
      col := { col with typeName := tn }
      if let some vals := enumTypes.get? tn.toLower then
        col := { col with enumVals := some vals }
      j := j + 1
      -- Skip type parameters like VARCHAR(255), DECIMAL(10, 2)
      if j < item.size && item[j]! == .lparen then
        match parseParenGroup item j with
        | some (_, next) => j := next
        | none => j := j + 1
  -- Scan inline column constraints
  while j < item.size do
    if isKw item[j]! "NOT" && j + 1 < item.size && isKw item[j + 1]! "NULL" then
      col := { col with notNull := true }
      j := j + 2
    else if isKw item[j]! "PRIMARY" && j + 1 < item.size && isKw item[j + 1]! "KEY" then
      col := { col with isKey := true, notNull := true }
      j := j + 2
    else if isKw item[j]! "UNIQUE" then
      col := { col with isKey := true }
      j := j + 1
    else if isKw item[j]! "REFERENCES" then
      match parseTableName item (j + 1) with
      | some (refTbl, next) =>
        col := { col with refTable := some refTbl }
        j := next
        if j < item.size && item[j]! == .lparen then
          match parseParenGroup item j with
          | some (_, afterCols) => j := afterCols
          | none => pure ()
      | none => j := j + 1
    else if isKw item[j]! "CHECK" then
      match parseParenGroup item (j + 1) with
      | some (inner, next) =>
        match parseCheckIn inner with
        | some (cName, vals) => tbl := { tbl with enums := tbl.enums.push (cName, vals) }
        | none => tbl := { tbl with unread := tbl.unread.push s!"{tbl.name}.{colName}: unsupported CHECK constraint" }
        j := next
      | none => j := j + 1
    else
      j := j + 1
  tbl := { tbl with cols := tbl.cols.push col }
  return tbl

end SqlDdl

def isSqlDdl (text : String) : Bool := SqlDdl.isSqlDdl text

/-- Read a SQL DDL file directly into `Sig × Onto`. -/
def readSqlDdl (g0 : Sig) (name : String) (text : String) (_file : String := "") : Sig × Onto := Id.run do
  let toks := SqlDdl.tokenize text
  let stmts := SqlDdl.splitStatements toks
  let mut enumTypes : Std.HashMap String (List String) := {}
  let mut tables : Array SqlDdl.TableDef := #[]
  let mut tableIdx : Std.HashMap String Nat := {}
  let mut unread : Array String := #[]
  for st in stmts do
    if st.isEmpty then continue
    if SqlDdl.isKw st[0]! "CREATE" then
      let mut i := 1
      while i < st.size && (SqlDdl.isKw st[i]! "OR" || SqlDdl.isKw st[i]! "REPLACE" ||
          SqlDdl.isKw st[i]! "TEMP" || SqlDdl.isKw st[i]! "TEMPORARY" || SqlDdl.isKw st[i]! "UNLOGGED" ||
          SqlDdl.isKw st[i]! "UNIQUE") do
        i := i + 1
      if i ≥ st.size then continue
      if SqlDdl.isKw st[i]! "TABLE" then
        i := i + 1
        if i + 2 < st.size && SqlDdl.isKw st[i]! "IF" && SqlDdl.isKw st[i + 1]! "NOT" && SqlDdl.isKw st[i + 2]! "EXISTS" then
          i := i + 3
        match SqlDdl.parseTableName st i with
        | some (tName, afterName) =>
          match SqlDdl.parseParenGroup st afterName with
          | some (body, _) =>
            let mut td : SqlDdl.TableDef := { name := tName }
            for item in SqlDdl.splitTopCommas body do
              td := SqlDdl.parseTableItem td enumTypes item
            tableIdx := tableIdx.insert tName.toLower tables.size
            tables := tables.push td
          | none => unread := unread.push s!"CREATE TABLE {tName}: missing column list"
        | none => unread := unread.push "CREATE TABLE: missing table name"
      else if SqlDdl.isKw st[i]! "TYPE" then
        match SqlDdl.parseTableName st (i + 1) with
        | some (tyName, next) =>
          if next + 1 < st.size && SqlDdl.isKw st[next]! "AS" && SqlDdl.isKw st[next + 1]! "ENUM" then
            match SqlDdl.parseParenGroup st (next + 2) with
            | some (inner, _) =>
              if let some vals := SqlDdl.parseValueList inner then
                enumTypes := enumTypes.insert tyName.toLower vals
              else unread := unread.push s!"CREATE TYPE {tyName}: unparsed ENUM values"
            | none => unread := unread.push s!"CREATE TYPE {tyName}: missing ENUM list"
          else unread := unread.push s!"CREATE TYPE {tyName}: unsupported type definition"
        | none => unread := unread.push "CREATE TYPE: missing type name"
      else if SqlDdl.isKw st[i]! "INDEX" then
        -- Storage-only index; no semantic rule
        pure ()
      else if let some what := SqlDdl.identVal? st[i]! then
        unread := unread.push s!"unsupported SQL statement: CREATE {what.toUpper}"
    else if SqlDdl.isKw st[0]! "ALTER" && st.size ≥ 3 && SqlDdl.isKw st[1]! "TABLE" then
      match SqlDdl.parseTableName st 2 with
      | some (tName, next) =>
        match tableIdx.get? tName.toLower with
        | some idx =>
          -- Handle `ALTER TABLE t ADD [CONSTRAINT name] FOREIGN KEY / PRIMARY KEY / UNIQUE / CHECK`
          if next < st.size && SqlDdl.isKw st[next]! "ADD" then
            let rest := st.extract (next + 1) st.size
            let td := SqlDdl.parseTableItem tables[idx]! enumTypes rest
            tables := tables.set! idx td
          else
            unread := unread.push s!"ALTER TABLE {tName}: unsupported alteration"
        | none => unread := unread.push s!"ALTER TABLE {tName}: unknown table"
      | none => unread := unread.push "ALTER TABLE: missing table name"
    else if SqlDdl.isKw st[0]! "DROP" || SqlDdl.isKw st[0]! "SET" || SqlDdl.isKw st[0]! "USE" then
      pure ()
    else if let some kw := SqlDdl.identVal? st[0]! then
      unread := unread.push s!"unsupported SQL statement: {kw.toUpper}"

  -- Convert parsed tables into Sig and Onto
  let mut g := g0
  let base := s!"urn:meta-ontology:{name}/"
  let mut o : Onto := { name := name, style := "sql-ddl" }
  let mut rules : Array RuleRec := #[]
  let mut tblIds : Std.HashMap String Nat := {}
  let mut colIds : Std.HashMap (String × String) Nat := {}
  -- Pass 1: register all tables as classes
  for td in tables do
    let (g', tid) := g.termId (base ++ td.name) name td.name
    g := g'
    g := g.setTerm tid fun t => { t with onto := name, kind := .cls, store := td.name }
    o := { o with terms := o.terms.push tid }
    tblIds := tblIds.insert td.name.toLower tid
  -- Pass 2: register columns and rules
  for td in tables do
    let some tid := tblIds.get? td.name.toLower | continue
    unread := unread ++ td.unread
    for col in td.cols do
      let pname := s!"{td.name}.{col.name}"
      let (g', pid) := g.termId (base ++ pname) name pname
      g := g'
      let k : Kind := if col.refTable.isSome then .prop else .data
      g := g.setTerm pid fun t => { t with onto := name, kind := k }
      o := { o with terms := o.terms.push pid }
      colIds := colIds.insert (td.name.toLower, col.name.toLower) pid
      rules := rules.push ⟨.dom pid tid, name⟩
      if col.notNull then
        rules := rules.push ⟨.minCard tid pid 1, name⟩
      if col.isKey then
        rules := rules.push ⟨.key tid pid, name⟩
      if let some refT := col.refTable then
        match tblIds.get? refT.toLower with
        | some rtid => rules := rules.push ⟨.rng pid rtid, name⟩
        | none => unread := unread.push s!"{pname}: REFERENCES unknown table {refT}"
      if let some vals := col.enumVals then
        if !vals.isEmpty then rules := rules.push ⟨.enum pid vals, name⟩
    for kCol in td.pks do
      match colIds.get? (td.name.toLower, kCol.toLower) with
      | some pid =>
        rules := rules.push ⟨.key tid pid, name⟩
        rules := rules.push ⟨.minCard tid pid 1, name⟩
      | none => unread := unread.push s!"{td.name}: PRIMARY KEY references unknown column {kCol}"
    for uCol in td.uniques do
      match colIds.get? (td.name.toLower, uCol.toLower) with
      | some pid =>
        rules := rules.push ⟨.key tid pid, name⟩
      | none => unread := unread.push s!"{td.name}: UNIQUE references unknown column {uCol}"
    for (fkCol, refT) in td.fks do
      match colIds.get? (td.name.toLower, fkCol.toLower), tblIds.get? refT.toLower with
      | some pid, some rtid =>
        g := g.setTerm pid fun t => { t with kind := .prop }
        rules := rules.push ⟨.rng pid rtid, name⟩
      | none, _ => unread := unread.push s!"{td.name}: FOREIGN KEY references unknown column {fkCol}"
      | _, none => unread := unread.push s!"{td.name}.{fkCol}: FOREIGN KEY REFERENCES unknown table {refT}"
    for (eCol, vals) in td.enums do
      match colIds.get? (td.name.toLower, eCol.toLower) with
      | some pid =>
        if !vals.isEmpty then rules := rules.push ⟨.enum pid vals, name⟩
      | none => unread := unread.push s!"{td.name}: CHECK references unknown column {eCol}"

  -- Dedup rules
  let mut seen : Std.HashSet Rule := {}
  let mut uniq : Array RuleRec := #[]
  for r in rules do
    if !seen.contains r.rule then
      seen := seen.insert r.rule
      uniq := uniq.push r
  o := { o with rules := uniq, unread := unread }
  return (g, o)

end MetaOntology
