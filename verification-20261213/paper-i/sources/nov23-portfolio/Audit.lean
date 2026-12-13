import TerminalFlow
import FlowInterface
import RegularClockThreshold
import OriginalRegularPhase
import OriginalClockWitness
import tail.ActualMixedGrade
import tail.PhysicalRows
import tail.FixedNetBridge
import TruncationDrift
import UpperStrip
import Lean
open Lean Elab Command

/- Mathematical declaration audit on the checked kernel environment. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 0

run_cmd do
  let env ← getEnv
  let targets : Array Name := #[`PaperI.TerminalFlow.sizeLE,
    `PaperI.TerminalFlow.sub,
    `PaperI.TerminalFlow.relative,
    `PaperI.TerminalFlow.relative_flow_bound,
    `PaperI.TerminalFlow.terminal_budget,
    `PaperI.TerminalFlowReview.fromCoordinates,
    `PaperI.TerminalFlowReview.relative_eq,
    `PaperI.TerminalFlowReview.follows_body,
    `PaperI.TerminalFlowReview.original_terminal_comparison,
    `PaperI.RegularClockThreshold.phase,
    `PaperI.RegularClockThreshold.flowX,
    `PaperI.RegularClockThreshold.flowY,
    `PaperI.RegularClockThreshold.orbit_phase,
    `PaperI.RegularClockThreshold.intrinsic_clock,
    `PaperI.RegularClockThreshold.genSq,
    `PaperI.RegularClockThreshold.generator_expansion,
    `PaperI.RegularClockThreshold.gram_bounds,
    `PaperI.RegularClockThreshold.physical_window,
    `PaperI.RegularClockThreshold.unbounded_raw_reciprocal,
    `PaperI.RegularClockThreshold.quarticCoefficients,
    `PaperI.RegularClockThreshold.original_quartic_phase,
    `PaperI.RegularClockThreshold.original_invariance,
    `PaperI.RegularClockThreshold.original_generator_norm,
    `PaperI.RegularClockThreshold.physicalData,
    `PaperI.RegularClockThreshold.original_state_window,
    `PaperI.RegularClockThreshold.original_five_directions,
    `PaperI.RegularClockThreshold.original_translation_stop,
    `PaperI.RegularClockThreshold.original_sigma_five,
    `PaperI.RegularClockThreshold.original_raw_cutoff_witness,
    `PaperI.RegularActualMixed.affineLinear,
    `PaperI.RegularActualMixed.scaledMonomial,
    `PaperI.RegularActualMixed.exactGrade,
    `PaperI.RegularActualMixed.actual_selected_minor,
    `PaperI.RegularActualMixed.homogenize,
    `PaperI.RegularActualMixed.grade_row_readout,
    `PaperI.RegularActualMixed.sampledPolynomial,
    `PaperI.RegularActualMixed.original_x_y_scaling,
    `PaperI.RegularActualMixed.eraseLower,
    `PaperI.RegularActualMixed.physical_selected_minor,
    `PaperI.RegularActualMixed.fixedNet_sampleMinor,
    `PaperI.TruncationDrift.orbit,
    `PaperI.TruncationDrift.speed,
    `PaperI.TruncationDrift.coefficients,
    `PaperI.TruncationDrift.phase_formula,
    `PaperI.TruncationDrift.invariant,
    `PaperI.TruncationDrift.initial,
    `PaperI.TruncationDrift.actual_body_equation,
    `PaperI.TruncationDrift.relative_drift,
    `PaperI.TruncationDrift.physical_window,
    `PaperI.TruncationDrift.no_fixed_raw_floor,
    `PaperI.UpperStrip.smoothUniformBound_mono,
    `PaperI.UpperStrip.upper_from_strip]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let newModules : Array Name := #[`TerminalFlow, `FlowInterface, `RegularClockThreshold, `OriginalRegularPhase, `OriginalClockWitness, `tail.ActualMixedGrade, `tail.PhysicalRows, `tail.FixedNetBridge, `TruncationDrift, `UpperStrip]
  let mut localNames : NameHashSet := {}
  let mut modules := #[]
  for m in env.header.moduleNames, md in env.header.moduleData do
    if newModules.contains m then
      modules := modules.push m
      for n in md.constNames do
        localNames := localNames.insert n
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

#print axioms PaperI.TerminalFlow.sizeLE
#print axioms PaperI.TerminalFlow.sub
#print axioms PaperI.TerminalFlow.relative
#print axioms PaperI.TerminalFlow.relative_flow_bound
#print axioms PaperI.TerminalFlow.terminal_budget
#print axioms PaperI.TerminalFlowReview.fromCoordinates
#print axioms PaperI.TerminalFlowReview.relative_eq
#print axioms PaperI.TerminalFlowReview.follows_body
#print axioms PaperI.TerminalFlowReview.original_terminal_comparison
#print axioms PaperI.RegularClockThreshold.phase
#print axioms PaperI.RegularClockThreshold.flowX
#print axioms PaperI.RegularClockThreshold.flowY
#print axioms PaperI.RegularClockThreshold.orbit_phase
#print axioms PaperI.RegularClockThreshold.intrinsic_clock
#print axioms PaperI.RegularClockThreshold.genSq
#print axioms PaperI.RegularClockThreshold.generator_expansion
#print axioms PaperI.RegularClockThreshold.gram_bounds
#print axioms PaperI.RegularClockThreshold.physical_window
#print axioms PaperI.RegularClockThreshold.unbounded_raw_reciprocal
#print axioms PaperI.RegularClockThreshold.quarticCoefficients
#print axioms PaperI.RegularClockThreshold.original_quartic_phase
#print axioms PaperI.RegularClockThreshold.original_invariance
#print axioms PaperI.RegularClockThreshold.original_generator_norm
#print axioms PaperI.RegularClockThreshold.physicalData
#print axioms PaperI.RegularClockThreshold.original_state_window
#print axioms PaperI.RegularClockThreshold.original_five_directions
#print axioms PaperI.RegularClockThreshold.original_translation_stop
#print axioms PaperI.RegularClockThreshold.original_sigma_five
#print axioms PaperI.RegularClockThreshold.original_raw_cutoff_witness
#print axioms PaperI.RegularActualMixed.affineLinear
#print axioms PaperI.RegularActualMixed.scaledMonomial
#print axioms PaperI.RegularActualMixed.exactGrade
#print axioms PaperI.RegularActualMixed.actual_selected_minor
#print axioms PaperI.RegularActualMixed.homogenize
#print axioms PaperI.RegularActualMixed.grade_row_readout
#print axioms PaperI.RegularActualMixed.sampledPolynomial
#print axioms PaperI.RegularActualMixed.original_x_y_scaling
#print axioms PaperI.RegularActualMixed.eraseLower
#print axioms PaperI.RegularActualMixed.physical_selected_minor
#print axioms PaperI.RegularActualMixed.fixedNet_sampleMinor
#print axioms PaperI.TruncationDrift.orbit
#print axioms PaperI.TruncationDrift.speed
#print axioms PaperI.TruncationDrift.coefficients
#print axioms PaperI.TruncationDrift.phase_formula
#print axioms PaperI.TruncationDrift.invariant
#print axioms PaperI.TruncationDrift.initial
#print axioms PaperI.TruncationDrift.actual_body_equation
#print axioms PaperI.TruncationDrift.relative_drift
#print axioms PaperI.TruncationDrift.physical_window
#print axioms PaperI.TruncationDrift.no_fixed_raw_floor
#print axioms PaperI.UpperStrip.smoothUniformBound_mono
#print axioms PaperI.UpperStrip.upper_from_strip
