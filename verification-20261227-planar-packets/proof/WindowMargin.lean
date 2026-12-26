import RetainResolved
import FiberCoupled
import PaperILean.TensorFrameBounds

/-! S595–602 and S643–673. A uniform buffer in the full ordered
coordinate space, including perturbations without permutation symmetry. -/
noncomputable section
namespace PaperI.PlanarPacket.Projected
open Matrix Set Retained
abbrev High := Square × BinaryCubic

def param (Y : High) : Fin 14 → ℝ := binaryParamEncode 0 Y.1 Y.2 0

def highSize (Y : High) := binaryMatrixHSNorm Y.1 + binaryCubicHSNorm Y.2

def rankFull (Y : High) := descendingSingularValues (binaryContractionMatrix Y.1 Y.2) 1
def rankShort (Y : High) := binaryShortContractionNorm Y.1 Y.2

theorem param_cont : Continuous param := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [param,binaryParamEncode] <;> fun_prop

theorem controls_cont :
    Continuous highSize ∧ Continuous rankFull ∧ Continuous rankShort := by
  have hf := continuous_least_descendingSingularValue.comp
    (continuous_binaryQuantContraction.comp param_cont)
  have hs := continuous_binaryQuantShortNorm.comp param_cont
  have hn := (continuous_binaryQuantMatrixNorm.add continuous_binaryQuantCubicNorm).comp param_cont
  simpa [Function.comp_def,param,rankFull,rankShort,highSize] using And.intro hn (And.intro hf hs)

theorem high_le (Y : High) : ‖Y‖ ≤ highSize Y := by
  have hq : 0 ≤ binaryMatrixHSNorm Y.1 := Real.sqrt_nonneg _
  have hc : 0 ≤ binaryCubicHSNorm Y.2 := Real.sqrt_nonneg _
  have h : 0 ≤ highSize Y := add_nonneg hq hc
  apply max_le
  · refine (pi_norm_le_iff_of_nonneg h).mpr fun i => (pi_norm_le_iff_of_nonneg h).mpr fun j => ?_
    rw [Real.norm_eq_abs]
    exact (abs_le_sqrt_sum_sq (fun ij : Fin 2 × Fin 2 => Y.1 ij.1 ij.2) (i,j)).trans
      (le_add_of_nonneg_right hc)
  · refine (pi_norm_le_iff_of_nonneg h).mpr fun i => (pi_norm_le_iff_of_nonneg h).mpr fun j =>
      (pi_norm_le_iff_of_nonneg h).mpr fun k => ?_
    rw [Real.norm_eq_abs]
    exact (abs_le_sqrt_sum_sq (fun ijk : Fin 2 × Fin 2 × Fin 2 => Y.2 ijk.1 ijk.2.1 ijk.2.2)
      (i,j,k)).trans (le_add_of_nonneg_left hq)

theorem uniform_buffer (A : ℝ) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ X Y : High, highSize X ≤ A → ‖Y-X‖ ≤ d →
      highSize Y ≤ A+1 ∧ (1/8 ≤ rankFull X → 1/16 ≤ rankFull Y) ∧
      (1/8 ≤ rankShort X → 1/16 ≤ rankShort Y) := by
  have hc := isCompact_closedBall (0 : High) (A+1)
  obtain ⟨hs,hf,ht⟩ := controls_cont
  obtain ⟨s,hsp,hS⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hs.continuousOn) 1 zero_lt_one
  obtain ⟨f,hfp,hF⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hf.continuousOn) (1/16) (by norm_num)
  obtain ⟨t,htp,hT⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous ht.continuousOn) (1/16) (by norm_num)
  let d := min 1 (min s (min f t)/2)
  have hd : d ≤ 1 := min_le_left _ _
  refine ⟨d,lt_min zero_lt_one (half_pos (lt_min hsp (lt_min hfp htp))),hd,?_⟩
  intro X Y hx hy
  have hn := (high_le X).trans hx
  have hx' : X ∈ Metric.closedBall (0 : High) (A+1) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    linarith
  have hy' : Y ∈ Metric.closedBall (0 : High) (A+1) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (show ‖Y‖ ≤ ‖X‖ + ‖Y-X‖ by simpa using norm_add_le X (Y-X)).trans
      (add_le_add hn (hy.trans hd))
  have hxy : dist Y X < min s (min f t) := by
    rw [dist_eq_norm]
    exact (hy.trans (min_le_right _ _)).trans_lt (half_lt_self (lt_min hsp (lt_min hfp htp)))
  obtain ⟨hs',hf',ht'⟩ := (show dist Y X < s ∧ dist Y X < f ∧ dist Y X < t by
    simpa only [lt_min_iff] using hxy)
  have e := hS Y hy' X hx' hs'
  have g := hF Y hy' X hx' hf'
  have j := hT Y hy' X hx' ht'
  rw [Real.dist_eq,abs_lt] at e g j
  exact ⟨by linarith,fun _ => by linarith,fun _ => by linarith⟩

#print axioms controls_cont
#print axioms high_le
#print axioms uniform_buffer
end PaperI.PlanarPacket.Projected
