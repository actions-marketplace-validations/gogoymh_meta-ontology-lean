import Lean

open Lean

private def audit (root : Name) (expected : NameSet) (listTheorems : Bool) : CoreM Unit := do
  let env ← getEnv
  let mut loaded : NameSet := {}
  let mut checked := 0
  let mut failed := false
  for mod in env.header.modules, data in env.header.moduleData do
    unless root.isPrefixOf mod.module && mod.hasData do continue
    loaded := loaded.insert mod.module
    unless expected.contains mod.module do
      IO.println s!"unexpected module: {mod.module}"
      failed := true
    for info in data.constants do
      let .thmInfo thm := info | continue
      let axs ← collectAxioms thm.name
      if listTheorems then IO.println s!"{mod.module} {thm.name} {axs}"
      checked := checked + 1
      for ax in axs do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          IO.println s!"disallowed axiom: {mod.module} {thm.name} {ax}"
          failed := true
  let missing := expected.toList.filter (!loaded.contains ·)
  for mod in missing do IO.println s!"missing module: {mod}"
  IO.println s!"audit: loaded {loaded.size} modules, missing {missing.length}, checked {checked} compiled theorem declarations (including private and compiler-generated)"
  if checked == 0 then throwError "no compiled theorem declarations"
  if failed || !missing.isEmpty then throwError "library axiom audit failed"

unsafe def main (args : List String) : IO Unit := do
  let listTheorems := args.head? == some "--list"
  let [root, manifest] := (if listTheorems then args.drop 1 else args) | throw <| IO.userError "expected root module and source manifest"
  let paths ← IO.FS.lines manifest
  let expected := NameSet.ofList <| paths.toList.map fun p =>
    ((p.dropEnd ".lean".length).toString.replace "/" ".").toName
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := root.toName, importAll := true }] {} (loadExts := true)
  (audit root.toName expected listTheorems).toIO' { fileName := manifest, fileMap := default } { env }
