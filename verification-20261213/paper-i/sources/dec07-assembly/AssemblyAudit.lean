import ShellBinary
import ShellClock
import ShellInverse
import ShellDensity
import Slots
import Peel
import Realize
import Owner
import RegularTables
import SheetArc
import Transfer
import Multiplicity
import Assembly
import MaskAgreement
import ScaleSum
import ClockTail
import SemialgebraicArcReadout
import ArcBoundaryCuts
import IntrinsicArcExpressions
import RegularRosterReadouts
import MeasurableShellStop
import BoundaryChecks
import RootRealCuts
import IndexedRootCuts
import GraphRelationStrata
import MeasurableGraphCoefficients
import OriginalCorrectionReadout
import RegularHalfArcStop
import RegularOmittedClock
import RegularOrdinarySheets
import RegularTangentPartition
import RegularActualSheetPartition
import RegularPieceOwnership
import RegularUniformSheets
import OrderedCutFamily
import OrdinarySheetRegularity
import IntrinsicClockPrimitive
import ScalarRelationExpansion
import PhysicalShellCount
import TerminalRemainder
import JointOrbitLevel
import RegularBodyClock
import RegularArcShellStop
import JointCutLists
import RegularSheetStop
import RegularGraphStop
import RegularRosterStop
import Lean
open Lean Elab Command

/-! Recheck the new and source-rebuilt declarations reached from the audited entries. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 0

run_cmd do
  let env ← getEnv
  let entryModules : Array Name := #[`ShellBinary,
    `ShellClock,
    `ShellInverse,
    `ShellDensity,
    `Slots,
    `Peel,
    `Realize,
    `Owner,
    `RegularTables,
    `SheetArc,
    `Transfer,
    `Multiplicity,
    `Assembly,
    `MaskAgreement,
    `ScaleSum,
    `ClockTail,
    `SemialgebraicArcReadout,
    `ArcBoundaryCuts,
    `IntrinsicArcExpressions,
    `RegularRosterReadouts,
    `MeasurableShellStop,
    `BoundaryChecks,
    `RootRealCuts,
    `IndexedRootCuts,
    `GraphRelationStrata,
    `MeasurableGraphCoefficients,
    `OriginalCorrectionReadout,
    `RegularHalfArcStop,
    `RegularOmittedClock,
    `RegularOrdinarySheets,
    `RegularTangentPartition,
    `RegularActualSheetPartition,
    `RegularPieceOwnership,
    `RegularUniformSheets,
    `OrderedCutFamily,
    `OrdinarySheetRegularity,
    `IntrinsicClockPrimitive,
    `ScalarRelationExpansion,
    `PhysicalShellCount,
    `TerminalRemainder,
    `JointOrbitLevel,
    `RegularBodyClock,
    `RegularArcShellStop,
    `JointCutLists,
    `RegularSheetStop,
    `RegularGraphStop,
    `RegularRosterStop]
  let replayModules : Array Name := #[`AlgebraicBranch,
    `AssignedCentralSamples,
    `AssignedNetVolume,
    `Audit,
    `MeasurableSampleLevels,
    `OriginalLabelSampling,
    `PaperILean.DeterminantRowPerturbation,
    `PaperILean.FixedNetCoefficientStage,
    `PaperILean.FlowPerturbationTolerance,
    `PaperILean.GradedBlockProjection,
    `PaperILean.GradedSamplingStability,
    `PaperILean.NecessitySeedJacobianDifferential,
    `PaperILean.NormalFibersJets,
    `PaperILean.NormalJacobianDeterminant,
    `PaperILean.NormalJacobianDifferential,
    `PaperILean.OrderedIntegralPerturbation,
    `PaperILean.OriginalHaarOrbitBody,
    `PaperILean.OriginalHaarOrbitPolynomial,
    `PaperILean.OriginalUpperFlowPerturbation,
    `PaperILean.RegularOriginalSlice,
    `PaperILean.RegularSampleLevels,
    `PaperILean.RegularSectionDifferential,
    `PaperILean.SamplingDeterminantStability,
    `RegularCorrectionActualLevelChart,
    `RegularCorrectionActualSlice,
    `RegularCorrectionAssignment,
    `RegularCorrectionBorel,
    `RegularCorrectionCellDimension,
    `RegularCorrectionDerivative,
    `RegularCorrectionDerivativeBounds,
    `RegularCorrectionFiberCount,
    `RegularCorrectionGrid,
    `RegularCorrectionLevelChart,
    `RegularCorrectionOrbitCells,
    `RegularCorrectionPacking,
    `RegularCorrectionQuantitative,
    `RegularCorrectionUniformSlice,
    `RegularIntervalPreparation,
    `RegularShell]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut targets : Array Name := #[]
  let mut localNames : NameHashSet := {}
  let mut localModules : Array Name := #[]
  for m in env.header.moduleNames, md in env.header.moduleData do
    if m.getRoot == `PaperILean || replayModules.contains m || entryModules.contains m then
      localModules := localModules.push m
      let before := targets.size
      for n in md.constNames do
        localNames := localNames.insert n
        if entryModules.contains m && !n.isInternalDetail && n.getString! != "sizeOf_spec" then
          let some ci := env.checked.get.find? n | throwError "missing declaration {n}"
          if ci.isTheorem then targets := targets.push n
      if entryModules.contains m && before == targets.size then throwError "no public theorems in {m}"
  for m in entryModules do
    unless localModules.contains m do throwError "target module not loaded {m}"
  let essential : Array Name := #[`PaperI.ShellAssembly.actual_roster_subdivision,
    `PaperI.ShellAssembly.Chart.roster_table,
    `PaperI.ShellAssembly.Chart.sheet_speed,
    `PaperI.ShellAssembly.Chart.mask_agreement,
    `PaperI.ShellAssembly.Atlas.agreement,
    `PaperI.ShellAssembly.Arc.restricted_cut,
    `PaperI.ShellAssembly.Arc.cut_interval,
    `PaperI.ShellAssembly.Arc.realize,
    `PaperI.ShellAssembly.Arc.stop_spec,
    `PaperI.ShellAssembly.Arc.actual_counts,
    `PaperI.ShellAssembly.Arc.physical,
    `PaperI.ShellAssembly.Atlas.owner_meas,
    `PaperI.ShellAssembly.Atlas.owner_unique,
    `PaperI.ShellAssembly.Atlas.original,
    `PaperI.ShellAssembly.Atlas.total,
    `PaperI.ShellAssembly.Atlas.physical,
    `PaperI.ShellAssembly.Atlas.scale_sum]
  for n in essential do
    unless targets.contains n do throwError "missing essential theorem {n}"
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
    s!"public entries = {targets.size}\nrechecked project bodies = {checked}\ntransitive declarations scanned = {seen.toList.length}\nallowed axioms encountered = {used}\n"
  liftIO <| IO.FS.writeFile (resultDir ++ "audited-entries.txt") (String.intercalate "\n" (targets.toList.map toString) ++ "\n")
  let mods := localModules
  liftIO <| IO.FS.writeFile (resultDir ++ "loaded-project-modules.txt") (String.intercalate "\n" (mods.toList.map toString) ++ "\n")
  logInfo m!"PASS: {targets.size} public entries, {checked} project bodies, {seen.toList.length} transitive mathematical declarations, axioms {used}."
