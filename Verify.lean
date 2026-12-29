import RadiiFlow

/-!
Run `lake build` and then `lake env lean Verify.lean` in the project directory.
The audit covers every declaration from the modules in `RadiiFlow`, including
private declarations.
-/

open Lean

private def sourceModules : IO NameSet := do
  let mut modules : NameSet := {}
  unless ← System.FilePath.pathExists "RadiiFlow.lean" do
    throw <| IO.userError "Run Verify.lean in the project directory."
  modules := modules.insert `RadiiFlow
  for path in (← System.FilePath.walkDir "RadiiFlow") do
    if path.extension == some "lean" then
      let stem := String.intercalate "." (path.withExtension "").components
      modules := modules.insert stem.toName
  return modules

private def isProjectModule (m : Name) : Bool :=
  (`RadiiFlow).isPrefixOf m

private def standardAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

/- Lean generates runtime implementations for recursive definitions and for
   constructor indices. The audit checks their axiom dependencies too. -/
private def isRuntimeImpl (env : Environment) (ci : ConstantInfo) : Bool := Id.run do
  let .defnInfo d := ci | return false
  if let some p := Compiler.isUnsafeRecName? d.name then
    let some original := env.find? p | return false
    return ci.isPartial && !original.isUnsafe && !original.isPartial
  let .str p "_impl" := d.name | return false
  return ci.isUnsafe && (isCtorIdxCore? env p).isSome && Compiler.getImplementedBy? env p == some d.name &&
    d.value.getUsedConstants.contains `getObjTagNat

run_cmd do
  let env ← getEnv
  let sources ← sourceModules
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  let mut modules : Nat := 0
  let mut used : NameSet := {}
  for m in env.header.moduleNames do
    unless isProjectModule m do continue
    unless sources.contains m do throwError "Imported module {m} has no source"
    let some i := env.getModuleIdx? m | throwError "Missing module {m}"
    modules := modules + 1
    for ci in env.header.moduleData[i.toNat]!.constants do
      let n := ci.name
      if let .axiomInfo _ := ci then throwError "Project axiom {n}"
      if ci.isUnsafe || ci.isPartial then
        unless isRuntimeImpl env ci do throwError "Unsafe or partial declaration {n}"
        logInfo m!"Lean generated the runtime implementation {n}."
      if ci.type.hasSorry || (ci.value? true).any Expr.hasSorry then
        throwError "Incomplete declaration {n}"
      for ax in (← collectAxioms n) do
        unless standardAxioms.contains ax do throwError "Unexpected axiom {ax} in {n}"
        used := used.insert ax
      decls := decls + 1
      if ci.isTheorem then thms := thms + 1
  unless thms > 0 do throwError "No theorems found"
  logInfo m!"Checked {decls} declarations, including {thms} theorems, in {modules} modules."
  logInfo m!"Axioms used by the library: {used.toList}"
  for m in sources do
    unless (env.getModuleIdx? m).isSome do logError m!"Source module {m} was not imported"


private def inProject (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some i => (`RadiiFlow).isPrefixOf env.header.moduleNames[i.toNat]!

/- Follow constants occurring in proof terms, including private results. -/
private partial def proofTerms (env : Environment) (n : Name)
    (seen : NameSet := {}) : NameSet := Id.run do
  if seen.contains n || !inProject env n then return seen
  let some ci := env.find? n | return seen
  let mut result := seen.insert n
  if let some term := ci.value? true then
    for d in term.getUsedConstants do
      result := proofTerms env d result
  return result

private def proofPaths : List (Name × List Name) := [
  (`RadiiFlow.theorem_1_1, [
    `RadiiFlow.Local.Solves.solve,
    `RadiiFlow.Local.Evolution.joint_smooth,
    `RadiiFlow.Entropy.lemma_2_1,
    `RadiiFlow.Regularity.parabolic_estimate,
    `RadiiFlow.Regularity.spatial_holder,
    `RadiiFlow.Regularity.all_orders,
    `RadiiFlow.Slab.restart,
    `RadiiFlow.Entropy.unique_on_closure,
    `RadiiFlow.Orbit.Evolution.smooth_convergence,
    `RadiiFlow.NormalizedSolution.unscale,
    `RadiiFlow.Motion.reparametrize,
    `RadiiFlow.Motion.Solves.unique,
    `RadiiFlow.curvature_ratio,
    `RadiiFlow.Entropy.lemma_2_2,
    `RadiiFlow.Estimates.lemma_2_4,
    `RadiiFlow.Estimates.lemma_2_5,
    `RadiiFlow.Estimates.lemma_2_6,
    `RadiiFlow.MaximalMotion.infinite,
    `RadiiFlow.Estimates.eq_2_2_sigma,
    `RadiiFlow.Estimates.great_circle_lower,
    `RadiiFlow.Estimates.eq_2_4_constant,
    `RadiiFlow.Estimates.lemma_2_7_second,
    `RadiiFlow.Estimates.classical_uniform_curvatures]),
  (`RadiiFlow.theorem_1_2, [
    `RadiiFlow.Local.Solves.solve,
    `RadiiFlow.Local.Evolution.joint_smooth,
    `RadiiFlow.Entropy.lemma_2_1,
    `RadiiFlow.Regularity.parabolic_estimate,
    `RadiiFlow.Regularity.spatial_holder,
    `RadiiFlow.Regularity.all_orders,
    `RadiiFlow.Slab.restart,
    `RadiiFlow.Entropy.unique_on_closure,
    `RadiiFlow.Orbit.Evolution.smooth_convergence,
    `RadiiFlow.NormalizedSolution.unscale,
    `RadiiFlow.Motion.reparametrize,
    `RadiiFlow.Motion.Solves.unique,
    `RadiiFlow.curvature_ratio,
    `RadiiFlow.Entropy.lemma_2_2,
    `RadiiFlow.Estimates.lemma_2_4,
    `RadiiFlow.Estimates.lemma_2_5,
    `RadiiFlow.Estimates.lemma_2_6,
    `RadiiFlow.MaximalMotion.infinite,
    `RadiiFlow.Gauss.classical_uniform_curvatures,
    `RadiiFlow.Gauss.uniform_test]),
  (`RadiiFlow.theorem_1_3, [
    `RadiiFlow.Local.Solves.solve,
    `RadiiFlow.Local.Evolution.joint_smooth,
    `RadiiFlow.Entropy.lemma_2_1,
    `RadiiFlow.Regularity.parabolic_estimate,
    `RadiiFlow.Regularity.spatial_holder,
    `RadiiFlow.Regularity.all_orders,
    `RadiiFlow.Slab.restart,
    `RadiiFlow.Entropy.unique_on_closure,
    `RadiiFlow.Orbit.Evolution.smooth_convergence,
    `RadiiFlow.NormalizedSolution.unscale,
    `RadiiFlow.Motion.reparametrize,
    `RadiiFlow.Motion.Solves.unique,
    `RadiiFlow.curvature_ratio,
    `RadiiFlow.Estimates.eq_2_2_sigma,
    `RadiiFlow.Estimates.great_circle_lower,
    `RadiiFlow.Estimates.eq_2_4_constant,
    `RadiiFlow.Estimates.lemma_2_7_second,
    `RadiiFlow.Reflection.uniform_gradient,
    `RadiiFlow.Entropy.remark_2_8_1,
    `RadiiFlow.Estimates.lemma_2_9_full,
    `RadiiFlow.Estimates.lemma_2_10_full,
    `RadiiFlow.Estimates.remark_2_8_2,
    `RadiiFlow.Orbit.Evolution.round_convergence]),
  (`RadiiFlow.example_4_1, [
    `RadiiFlow.LossLocal.example_4_1_smooth,
    `RadiiFlow.LossLocal.Setup.solve,
    `RadiiFlow.LossLocal.Path.perturbed_bound,
    `RadiiFlow.Loss.example_4_1_ellipticity,
    `RadiiFlow.Motion.reparametrize,
    `RadiiFlow.Motion.Solves.unique])]

run_cmd do
  let env ← getEnv
  for (result, steps) in proofPaths do
    let some thm := env.find? result | throwError "Missing result {result}"
    unless thm.isTheorem do throwError "Expected theorem {result}"
    let used := proofTerms env result
    for step in steps do
      unless used.contains step do throwError "{result} no longer uses {step}"
    logInfo m!"Checked {steps.length} proof dependencies for {result}."

