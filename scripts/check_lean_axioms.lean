import Lean

open Lean in
run_cmd do
  let environment ← getEnv
  let modules := environment.header.imports.map (·.module) |>.filter (fun name => name != `Lean && name != `Init)
  let indices ← modules.mapM fun name =>
    match environment.getModuleIdx? name with
    | some index => pure index
    | none => throwError "Could not audit the Lean module {name}"
  let mut checked := 0
  for (name, declaration) in environment.constants.toList do
    -- Compiler-generated helpers are checked through the declarations that use them.
    let fromSource := (declRangeExt.find? environment name).isSome || (declaration matches .axiomInfo _)
    if fromSource && !declaration.isUnsafe && (environment.getModuleIdxFor? name).any (indices.contains ·) then
      let (_, dependencies) := ((CollectAxioms.collect name).run environment).run {}
      unless dependencies.axioms.isEmpty do
        throwError "{name} depends on axioms: {dependencies.axioms}"
      checked := checked + 1
  if checked == 0 then
    throwError "No Lean declarations were audited"
  IO.println s!"{checked} Lean source declarations audited with no axiom dependencies"
