import RegularCorrectionBorel
import RegularCorrectionQuantitative
import RegularCorrectionGrid
import RegularCorrectionAssignment
import RegularCorrectionLevelChart
import RegularCorrectionDerivative
import RegularCorrectionActualSlice
import RegularCorrectionDerivativeBounds
import RegularCorrectionUniformSlice
import RegularCorrectionActualLevelChart
import RegularCorrectionFiberCount
import RegularCorrectionCellDimension
import RegularCorrectionOrbitCells
import RegularCorrectionPacking
import RegularShell
import PaperILean.GradedSamplingStability
import PaperILean.FlowPerturbationTolerance
import PaperILean.RegularOriginalSlice
import PaperILean.RegularSampleLevels
import AssignedCentralSamples
import AssignedNetVolume
import Lean
open Lean Elab Command

/-! Recheck the new and source-rebuilt declarations reached from the audited entries. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 0

run_cmd do
  let env ← getEnv
  let targets : Array Name := #[`PaperI.RegularCorrectionBorel.exists_continuous_correction,
    `PaperI.RegularCorrectionBorel.exists_borel_correction_assignment,
    `PaperI.RegularCorrectionQuantitative.existsUnique_correction_of_derivative_bound,
    `PaperI.RegularCorrectionQuantitative.existsUnique_correction_of_second_derivative_bound,
    `PaperI.RegularCorrection.exists_fixed_lattice,
    `PaperI.RegularCorrection.exists_fixed_euclidean_lattice,
    `PaperI.RegularCorrection.exists_lattice_extent,
    `PaperI.RegularCorrection.exists_borel_fixed_grid_assignment,
    `PaperI.RegularCorrectionLevelChart.exists_local_level_graph,
    `PaperI.RegularCorrectionLevelChart.eventually_level_eq_self,
    `PaperI.RegularCorrectionDerivative.translationStop_after_correction,
    `PaperI.RegularCorrectionDerivative.directionalCoefficient_affine_covariance,
    `PaperI.RegularCorrectionDerivative.outputMap_hasFDerivAt_zero,
    `PaperI.RegularCorrectionDerivative.outputMap_hasFDerivAt_selectedPivot,
    `PaperI.RegularCorrectionDerivative.contDiff_outputMap,
    `PaperI.RegularCorrectionDerivative.orbitOutputMap_fderiv_bodyMinor,
    `PaperI.RegularCorrectionDerivative.orbitOutputMap_fderiv_surjective,
    `PaperI.RegularCorrectionActualSlice.euclidean_sliceInclusion_norm,
    `PaperI.RegularCorrectionActualSlice.contDiff_euclideanOutputMap,
    `PaperI.RegularCorrectionActualSlice.euclideanOutputMap_hasFDerivAt_zero,
    `PaperI.RegularCorrectionActualSlice.existsUnique_actualSlice_correction,
    `PaperI.RegularCorrectionDerivative.uniform_iteratedFDeriv_bound,
    `PaperI.RegularCorrectionDerivative.uniform_euclidean_hessian_bound,
    `PaperI.RegularCorrectionUniformSlice.exists_uniform_actualSlice_radius,
    `PaperI.RegularCorrectionActualLevelChart.exists_actual_five_output_level_chart,
    `PaperI.RegularCorrectionFiberCount.published_bounded_actual_full_rank_level_card_bound,
    `PaperI.RegularCorrectionFiberCount.discreteTopology_of_full_rank_level,
    `PaperI.RegularCorrectionFiberCount.published_bounded_full_rank_level_card_bound,
    `PaperI.RegularCorrectionPacking.cell_dimension_le_one_of_local_coordinate,
    `PaperI.RegularCorrectionPacking.five_output_cell_dimension_le_one,
    `PaperI.RegularCorrectionPacking.five_output_cell_dimension_of_surjective_derivative,
    `PaperI.RegularCorrectionPacking.point_cell_subsingleton,
    `PaperI.RegularCorrectionPacking.actual_five_output_cell_dimension,
    `PaperI.RegularCorrectionPacking.relative_of_common_correction,
    `PaperI.RegularCorrectionPacking.relative_matrix_entries_of_common_correction,
    `PaperI.RegularCorrectionPacking.source_relative_radius_of_common_correction,
    `PaperI.RegularCorrectionPacking.corrected_point_cell_packing,
    `RegularIntervalPreparation.interval_of_finite_bands,
    `RegularIntervalPreparation.comparable_on_interval,
    `RegularIntervalPreparation.derivative_bound,
    `RegularIntervalPreparation.derivative_tower,
    `RegularIntervalPreparation.round_original_level,
    `RegularIntervalPreparation.balanced_terms,
    `RegularIntervalPreparation.complex_factor_on_shell,
    `RegularIntervalPreparation.width_from_powers,
    `RegularIntervalPreparation.positive_polynomial_branch,
    `RegularIntervalPreparation.factored_coefficient_on_shell,
    `RegularIntervalPreparation.root_separation_on_shell,
    `RegularIntervalPreparation.relation_of_factored_spatial_coefficients,
    `RegularIntervalPreparation.derivative_tower_on_polynomial_shell,
    `RegularIntervalPreparation.first_unit_tail,
    `PaperI.FixedNetCoefficientStage.fullEnvelope_polynomial_bound,
    `PaperI.FixedNetCoefficientStage.directEnvelope_polynomial_bound,
    `PaperI.FixedNetCoefficientStage.squaredEnvelope_polynomial_bound,
    `PaperI.SamplingDeterminantStability.sampling_determinant_stability_stage,
    `PaperI.GradedSamplingStability.graded_sampling_determinant_stability_stage,
    `PaperI.FlowPerturbationTolerance.original_upper_flow_power_tolerance_stage,
    `PaperI.RegularOriginalSlice.fixed_slice_rounding,
    `PaperI.RegularSampleLevels.exists_one_sided_room,
    `PaperI.RegularSampleLevels.fixed_levels_of_positive_derivative,
    `PaperI.RegularSampleLevels.frozen_location_error,
    `PaperI.OriginalLabelSampling.original_coordinates,
    `PaperI.OriginalLabelSampling.original_derivatives,
    `PaperI.OriginalLabelSampling.central_original_growth,
    `PaperI.OriginalLabelSampling.levelCodes_card,
    `PaperI.OriginalLabelSampling.floor_mem_levelCodes,
    `PaperI.OriginalLabelSampling.measurable_level_time,
    `PaperI.OriginalLabelSampling.measurable_ordered_samples,
    `PaperI.OriginalLabelSampling.assigned_central_samples,
    `PaperI.AssignedNetVolume.measurable_scaleEvent,
    `PaperI.AssignedNetVolume.assigned_class_volume]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let newModules : Array Name := #[`PaperILean.NormalFibersJets,
    `PaperILean.NormalJacobianDeterminant,
    `PaperILean.NormalJacobianDifferential,
    `PaperILean.NecessitySeedJacobianDifferential,
    `PaperILean.OriginalHaarOrbitPolynomial,
    `PaperILean.OriginalHaarOrbitBody,
    `PaperILean.RegularSectionDifferential,
    `RegularCorrectionBorel,
    `RegularCorrectionQuantitative,
    `RegularCorrectionGrid,
    `RegularCorrectionAssignment,
    `RegularCorrectionLevelChart,
    `RegularCorrectionDerivative,
    `RegularCorrectionActualSlice,
    `RegularCorrectionDerivativeBounds,
    `RegularCorrectionUniformSlice,
    `RegularCorrectionActualLevelChart,
    `RegularCorrectionFiberCount,
    `RegularCorrectionCellDimension,
    `RegularCorrectionOrbitCells,
    `RegularCorrectionPacking,
    `PaperILean.RegularOriginalSlice,
    `PaperILean.RegularSampleLevels,
    `PaperILean.DeterminantRowPerturbation,
    `PaperILean.SamplingDeterminantStability,
    `PaperILean.GradedBlockProjection,
    `PaperILean.GradedSamplingStability,
    `PaperILean.OrderedIntegralPerturbation,
    `PaperILean.OriginalUpperFlowPerturbation,
    `PaperILean.FlowPerturbationTolerance,
    `PaperILean.FixedNetCoefficientStage,
    `RegularIntervalPreparation,
    `AlgebraicBranch,
    `RegularShell,
    `OriginalLabelSampling,
    `MeasurableSampleLevels,
    `AssignedCentralSamples,
    `AssignedNetVolume]
  let mut localNames : NameHashSet := {}
  let mut modules := #[]
  for m in env.header.moduleNames, md in env.header.moduleData do
    if newModules.contains m then
      modules := modules.push m
      for n in md.constNames do
        localNames := localNames.insert n
  for m in newModules do
    unless modules.contains m do throwError "source-rebuilt module not loaded {m}"
  let mut pending := targets
  let mut seen : NameHashSet := {}
  let mut checked := 0
  let mut used := #[]
  let mut rows := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.checked.get.find? n | throwError "missing declaration {n}"
    if ci.isUnsafe || ci.isPartial then throwError "unsafe or partial mathematical dependency {n}"
    if ci.type.hasSorry || ci.type.hasMVar || ci.type.hasFVar then throwError "unclosed or placeholder type {n}"
    pending := pending ++ ci.type.getUsedConstants
    match ci with
    | .axiomInfo _ =>
      unless allowed.contains n do throwError "unapproved transitive axiom {n}"
      used := used.push n
    | .inductInfo v =>
      pending := pending ++ v.ctors.toArray
    | _ => pure ()
    if let some body := ci.value? true then
      if body.hasSorry || body.hasMVar || body.hasFVar then throwError "unclosed or placeholder body {n}"
      pending := pending ++ body.getUsedConstants
      if localNames.contains n then
        match Kernel.check env {} ci.type with
        | .error _ => throwError "kernel type failure {n}"
        | .ok _ => pure ()
        let actual ← match Kernel.check env {} body with
          | .error _ => throwError "kernel body failure {n}"
          | .ok t => pure t
        unless Kernel.isDefEqGuarded env {} actual ci.type do throwError "kernel type mismatch {n}"
        checked := checked+1
        rows := rows.push s!"{n}\t{ci.type.hash}\t{body.hash}"
    else if localNames.contains n then
      match ci with
      | .inductInfo _ | .ctorInfo _ | .recInfo _ =>
        match Kernel.check env {} ci.type with
        | .ok _ => pure ()
        | .error _ => throwError "kernel inductive/constructor/recursor type failure {n}"
      | _ => throwError "unexpected bodyless portfolio declaration {n}"
  for n in targets do
    unless localNames.contains n && seen.contains n do throwError "uncounted public result {n}"
    let ax ← collectAxioms n
    for a in ax do
      unless allowed.contains a do throwError "unapproved axiom {a} in {n}"
    logInfo m!"{n} -> {ax}"
  let resultDir : String := "evidence/"
  liftIO <| IO.FS.createDirAll resultDir
  liftIO <| IO.FS.writeFile (resultDir ++ "kernel-bodies.tsv") (String.intercalate "\n" rows.toList ++ "\n")
  liftIO <| IO.FS.writeFile (resultDir ++ "closure-summary.txt")
    s!"public entries = {targets.size}\nrechecked portfolio bodies = {checked}\ntransitive declarations scanned = {seen.toList.length}\nallowed axioms encountered = {used}\n"
  let mods := env.header.moduleNames.filter fun n => n.getRoot == `PaperILean || newModules.contains n
  liftIO <| IO.FS.writeFile (resultDir ++ "loaded-project-modules.txt") (String.intercalate "\n" (mods.toList.map toString) ++ "\n")
  logInfo m!"PASS: {targets.size} public entries, {checked} portfolio bodies, {seen.toList.length} transitive mathematical declarations, axioms {used}."
