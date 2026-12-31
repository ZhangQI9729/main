import Kawasaki
import Lean.Util.CollectAxioms

/- Audit only. No declarations in the proofs import this command. -/
/-- Cross-check the numbered theorem environments of the supplied manuscript.
The matching is structural. Mathematical correspondence is recorded in ProofMap.md. -/
private def checkManuscript (index : String) : IO Unit := do
  -- The release includes the TeX source in paper/. In the working tree
  -- the original manuscript sits immediately above the Lean project.
  let source : System.FilePath := if index.contains "(paper/Kawasaki_T2_dynamical_proof.tex" then
    "paper/Kawasaki_T2_dynamical_proof.tex" else "../Kawasaki_T2_dynamical_proof.tex"
  unless ← source.pathExists do
    throw <| IO.userError s!"Missing manuscript for the index check: {source}"
  let lines := ((← IO.FS.readFile source).splitOn "\n").toArray
  let mut count := 0
  for i in [:lines.size] do
    for kind in ["lemma","proposition","theorem","corollary"] do
      unless lines[i]!.startsWith ("\\begin{" ++ kind ++ "}") do continue
      let heading := lines[i]! ++ (lines[i+1]?.getD "")
      let some suffix := (heading.splitOn "\\label{")[1]? |
        throw <| IO.userError s!"Missing label at line {i+1}"
      let label := (suffix.splitOn "}").head!
      let mut j := i
      while j < lines.size && !(lines[j]!.contains ("\\end{" ++ kind ++ "}")) do
        j := j+1
      let ref := "[" ++ toString (i+1) ++ "–" ++ toString (j+1) ++ "](" ++ source.toString ++
        "#L" ++ toString (i+1) ++ ") `" ++ label ++ "`"
      unless j < lines.size && (index.splitOn ref).length == 2 do
        throw <| IO.userError s!"Missing or duplicate index entry for {label}"
      count := count+1
  unless count == 52 do throw <| IO.userError s!"Unexpected theorem count {count}"
  IO.println s!"Checked {count} TeX labels and statement ranges against ProofMap.md"

private def checkAnchor (item name mod : String) : IO Unit := do
  let path := mod.replace "." "/" ++ ".lean"
  let some suffix := (item.splitOn ("(" ++ path ++ "#L"))[1]? |
    throw <| IO.userError s!"Index points to the wrong module for {name}"
  let some i := (suffix.splitOn ")").head!.toNat? |
    throw <| IO.userError s!"Invalid line number for {name}"
  let lines := ((← IO.FS.readFile path).splitOn "\n").toArray
  let some text := lines[i-1]? | throw <| IO.userError s!"Broken link for {name}"
  let some decl := (text.splitOn "theorem ")[1]? | throw <| IO.userError s!"No theorem on {path}:{i}"
  let shortName := (decl.splitOn " ").head!
  unless i > 0 && (name.endsWith ("." ++ shortName) || shortName == "_root_." ++ name) do
    throw <| IO.userError s!"Theorem mismatch on {path}:{i} for {name}"

open Lean in
run_cmd do
  let env ← getEnv
  let mut modules : NameSet := {}
  let mut roots := #[]
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`Kawasaki).isPrefixOf m then
      modules := modules.insert m
      roots := roots ++ data.constNames
  let mut count : Nat := 0
  for f in ← System.FilePath.readDir "Kawasaki" do
    if f.path.extension == some "lean" then
      let mod := Name.str `Kawasaki f.path.fileStem.get!
      unless modules.contains mod do throwError m!"Module absent from audit: {mod}"
      count := count + 1
  unless count > 0 ∧ roots.size > 0 do throwError "No project declarations loaded"
  logInfo m!"Auditing {count} source modules and their root, {roots.size} declarations including generated declarations"
  let index ← IO.FS.readFile "ProofMap.md"
  checkManuscript index
  let mut entries : NameSet := {}
  for item in (index.splitOn "[`").drop 1 do
    let name := ("Kawasaki." ++ (item.splitOn "`]").head!).toName
    let some (.thmInfo _) := env.find? name | throwError m!"Not a theorem: {name}"
    let some idx := env.getModuleIdxFor? name | throwError m!"Missing module for {name}"
    let m := env.header.moduleNames[idx.toNat]!
    unless modules.contains m do throwError m!"Not a project theorem: {name}"
    checkAnchor item name.toString m.toString
    entries := entries.insert name
  unless entries.size > 0 do throwError "Empty theorem index"
  logInfo m!"ProofMap.md references {entries.size} distinct checked theorems"
  let (_, result) := ((roots.forM CollectAxioms.collect).run env).run {}
  logInfo m!"Axioms used by all project declarations: {result.axioms}"
  for ax in result.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError m!"Unexpected axiom {ax}"
  -- Check actual proof dependencies, including the critical branch before it
  -- is packaged with the estimates in the statement of the main theorem.
  let core := #[`Kawasaki.Auxiliary.sampled_ensemble,
    `Kawasaki.Auxiliary.Ensemble.noise_mom,
    `Kawasaki.Auxiliary.Ensemble.noise_error,
    `Kawasaki.Auxiliary.Ensemble.wick_diff_ext,
    `Kawasaki.Auxiliary.Ensemble.var_diff,
    `Kawasaki.Cutoff.compare_grid,
    `Kawasaki.Auxiliary.Ensemble.energy_bound,
    `Kawasaki.Auxiliary.Ensemble.forcing_bound,
    `Kawasaki.Auxiliary.Ensemble.response_blocks,
    `Kawasaki.Auxiliary.Ensemble.regular,
    `Kawasaki.Auxiliary.Ensemble.Regular.full_mom,
    `Kawasaki.Auxiliary.Ensemble.Regular.full_error,
    `Kawasaki.Auxiliary.Ensemble.Regular.prepX,
    `Kawasaki.Auxiliary.Ensemble.Regular.prep0,
    `Kawasaki.Auxiliary.Ensemble.Regular.prep1,
    `Kawasaki.RadialProfile.critical_preparation]
  let stat := `Kawasaki.RadialProfile.critical_estimates
  let crit := `Kawasaki.Equilibrium.critical_main
  let main := `Kawasaki.thm_main
  let exactProfile := `Kawasaki.CriticalProfile.thm_main
  let downstream := #[crit, `Kawasaki.Equilibrium.stable_main, `Kawasaki.dynamical_limit,
    `Kawasaki.Reversal.gaussian_ac, `Kawasaki.MartingaleProblem.unique,
    `Kawasaki.Equilibrium.MainResult.canonical_limit, `Kawasaki.Equilibrium.MainResult.prescribed_limit]
  let radii := #[`Kawasaki.RadialProfile.critical_real_sums,
    `Kawasaki.Auxiliary.Ensemble.Regular.radius_marginal,
    `Kawasaki.Auxiliary.Ensemble.Regular.full_radius, `Kawasaki.Chaos.disk_grid,
    `Kawasaki.Chaos.disk_symbol, `Kawasaki.Chaos.fitted_variance,
    `Kawasaki.Auxiliary.grid_radius_fade]
  for root in #[stat, crit, main, exactProfile] do
    let (_, proof) := ((CollectAxioms.collect root).run env).run {}
    let required := if root == stat then core ++ radii
      else if root == crit then core.push `Kawasaki.Reversal.gaussian_ac
      else core ++ radii ++ downstream ++ #[stat, main]
    if proof.visited.contains `Kawasaki.LatticeMoments.real_cut then
      throwError m!"Stationary transfer used to obtain the microscopic cutoff estimate in {root}"
    for n in required do
      unless proof.visited.contains n do throwError m!"{root} does not use {n}"
    if root == stat then
      for n in downstream ++ #[main, exactProfile] do
        if proof.visited.contains n then throwError m!"Unexpected dependence on {n} in {root}"
    logInfo m!"Critical proof dependencies checked for {root}"

#print axioms Kawasaki.thm_main
#print axioms Kawasaki.CriticalProfile.thm_main
#print axioms Kawasaki.critical_instance
#print axioms Kawasaki.stable_instance
#print axioms Kawasaki.RadialProfile.critical_remainder
#print axioms Kawasaki.RadialProfile.critical_preparation
#print axioms Kawasaki.RadialProfile.critical_estimates
#print axioms Kawasaki.RadialProfile.lattice_moments
#print axioms Kawasaki.RadialProfile.auxwick_real
#print axioms Kawasaki.LatticeMoments.real_cut
#print axioms Kawasaki.RadialProfile.wick_tests_real
#print axioms Kawasaki.Equilibrium.integrated_real
#print axioms Kawasaki.StationarySolution.radius_drift
#print axioms Kawasaki.MartingaleProblem.unique
#print axioms Kawasaki.Energy.fixed_mean

#print axioms Kawasaki.Energy.WickTriple.drift_limit
#print axioms Kawasaki.Convolution.TwoSided.critical_energy

#print axioms Kawasaki.Convolution.Limits.real_radius
#print axioms Kawasaki.Convolution.Limits.shift_cubic
#print axioms Kawasaki.Wick.Canonical.real_gibbs

#print axioms Kawasaki.Energy.enhanced_bound
#print axioms Kawasaki.Energy.enhanced_difference
#print axioms Kawasaki.Convolution.TwoSided.energy_estimates

#print axioms Kawasaki.Energy.projected_exists
#print axioms Kawasaki.Energy.galerkin_estimates
#print axioms Kawasaki.Energy.disk_evolution
#print axioms Kawasaki.Energy.Evolution.disk_limit
#print axioms Kawasaki.Convolution.TwoSided.galerkin

#print axioms Kawasaki.Comparison.schauder
#print axioms Kawasaki.Convolution.full_extension
#print axioms Kawasaki.Convolution.ReductionOn.cubic
#print axioms Kawasaki.WindowProblem.critical_reduction

#print axioms Kawasaki.def_martingale_iff
#print axioms Kawasaki.Energy.diskRun_initial
#print axioms Kawasaki.Energy.diskRun_control
#print axioms Kawasaki.Energy.stopped_derivative
#print axioms Kawasaki.Energy.control_direction_bound

#print axioms Kawasaki.Energy.sharpPowers_derivative
#print axioms Kawasaki.Energy.sharpDirection_bound
#print axioms Kawasaki.Energy.sharpLocalizer_diff_bound
#print axioms Kawasaki.Energy.band_monotone
#print axioms Kawasaki.Energy.Galerkin.controlled_growth
#print axioms Kawasaki.Energy.initialDerivative_past

#print axioms Kawasaki.Energy.PredictableControl.ito
#print axioms Kawasaki.Energy.ItoIntegral.isometry
#print axioms Kawasaki.Energy.ItoIntegral.unique
#print axioms Kawasaki.Energy.ItoIntegral.shift
#print axioms Kawasaki.Energy.ItoIntegral.ibp
#print axioms Kawasaki.Energy.ItoIntegral.traces

#print axioms Kawasaki.Energy.stoppedControl_predictable
#print axioms Kawasaki.Energy.ItoIntegral.zeta_derivative
#print axioms Kawasaki.Energy.deltaZeta_bound
#print axioms Kawasaki.Energy.SmoothTest.bel_identity
#print axioms Kawasaki.Energy.localized_bel
#print axioms Kawasaki.Energy.bel_segment

#print axioms Kawasaki.Convolution.Limits.uniform_tail
#print axioms Kawasaki.Energy.cylinder_L1
#print axioms Kawasaki.Energy.bel_product
#print axioms Kawasaki.Convolution.disk_bel
#print axioms Kawasaki.Convolution.BELModulus.tv
#print axioms Kawasaki.Convolution.critical_bel

#print axioms Kawasaki.Energy.Evolution.ou_law
#print axioms Kawasaki.Energy.stable_trace
#print axioms Kawasaki.Energy.Evolution.ou_contraction
#print axioms Kawasaki.Energy.Family.ou_limit
#print axioms Kawasaki.Energy.stable_ou

#print axioms Kawasaki.RadialProfile.critical_preliminary_uniform

#print axioms Kawasaki.global_problem
#print axioms Kawasaki.EquilibriumConclusion.cylinder
#print axioms Kawasaki.Reversal.logarithmic_derivative
#print axioms Kawasaki.Reversal.direction_real
#print axioms Kawasaki.Reversal.test_sobolev
#print axioms Kawasaki.Reversal.score_drift

#print axioms Kawasaki.WindowProblem.drivers
#print axioms Kawasaki.WindowProblem.pathwise
#print axioms Kawasaki.WindowProblem.joint_law
#print axioms Kawasaki.Cutoff.compare_grid
#print axioms Kawasaki.Chaos.disk_grid
#print axioms Kawasaki.Auxiliary.Ensemble.Regular.full_radius
#print axioms Kawasaki.RadialProfile.gaussrem_uniform

#print axioms Kawasaki.Auxiliary.Scale.bq
#print axioms Kawasaki.Auxiliary.terminal_hermite
#print axioms Kawasaki.Auxiliary.Dbound
#print axioms Kawasaki.Auxiliary.errorHermite
#print axioms Kawasaki.RadialProfile.critical_hermite


#print axioms Kawasaki.Auxiliary.Scale.highq
#print axioms Kawasaki.Auxiliary.Scale.gram
#print axioms Kawasaki.Auxiliary.Scale.tensor
#print axioms Kawasaki.Auxiliary.Scale.tensor_difference
#print axioms Kawasaki.Auxiliary.ordered
#print axioms Kawasaki.Auxiliary.simplex_limit
#print axioms Kawasaki.Auxiliary.nested_past
#print axioms Kawasaki.Auxiliary.iterated_limit
#print axioms Kawasaki.Auxiliary.cubic_tail


#print axioms Kawasaki.Chaos.count_young
#print axioms Kawasaki.Chaos.tailw
#print axioms Kawasaki.Chaos.spectral_walk
#print axioms Kawasaki.Chaos.spectral_difference

