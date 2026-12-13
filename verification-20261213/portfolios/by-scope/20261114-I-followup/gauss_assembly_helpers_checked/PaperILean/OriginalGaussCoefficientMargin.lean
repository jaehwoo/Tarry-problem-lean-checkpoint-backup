import PaperILean.OriginalHaarOrbitBody
import PaperILean.DirectionalCoefficientBounds
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Calculus.MeanValue

/-! Stability of the complete parent coefficient vector when the relative
Gauss frame moves in a unit box. Every positive coefficient is retained. -/
noncomputable section
namespace PaperI
open Set Metric

private abbrev GaussFrame := Fin 6 → ℝ

private theorem gaussPullback_joint_contDiff (k : ℕ) :
    ContDiff ℝ ⊤ (fun g : CoefficientSpace k × GaussFrame =>
      originalUpperCoefficientPullback g.1 g.2) := by
  let c : GaussFrame → PhysicalSpace := fun g => ![g 2,g 4,g 5]
  let B : GaussFrame → Fin 3 → Fin 3 → ℝ := originalUpperLinearMatrix
  have hc : ContDiff ℝ ⊤ c := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_apply ℝ ℝ 2
    · exact contDiff_apply ℝ ℝ 4
    · exact contDiff_apply ℝ ℝ 5
  have hB : ContDiff ℝ ⊤ B := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    fin_cases i <;> fin_cases j <;> simp [B,originalUpperLinearMatrix] <;> fun_prop
  exact NecessitySeedJacobian.contDiff_affineCoefficientMap_joint
    (fun g : CoefficientSpace k × GaussFrame => c g.2)
    (fun g : CoefficientSpace k × GaussFrame => B g.2)
    (fun g : CoefficientSpace k × GaussFrame => g.1)
    (hc.comp contDiff_snd) (hB.comp contDiff_snd) contDiff_fst

theorem originalGauss_complete_pullback_variation (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (F : CoefficientSpace k) (H : ℝ), 1 ≤ H →
      coefficientEuclideanNorm F ≤ H → ∀ g h : GaussFrame, ‖g‖ ≤ 1 → ‖h‖ ≤ 1 →
      coefficientEuclideanNorm
        (originalUpperCoefficientPullback F g - originalUpperCoefficientPullback F h)
        ≤ C * H * ‖g-h‖ := by
  let X := CoefficientSpace k × GaussFrame
  let Q : X → CoefficientSpace k := fun g => originalUpperCoefficientPullback g.1 g.2
  have hDQ : Continuous (fderiv ℝ Q) :=
    ((gaussPullback_joint_contDiff k).fderiv_right (m := 0) (by simp)).continuous
  have hQ : Differentiable ℝ Q := (gaussPullback_joint_contDiff k).differentiable (by simp)
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0 : X) 1).exists_bound_of_continuousOn
    (f := fderiv ℝ Q) hDQ.continuousOn
  let D' := max 1 D
  let C := max 1 (Real.sqrt (Fintype.card (MonomialIndex k) : ℝ) * D')
  refine ⟨C,le_max_left _ _,?_⟩
  intro F H hH hF g h hg hh
  have hH0 : 0 < H := by linarith
  let Fs : CoefficientSpace k := H⁻¹ • F
  have hFs : ‖Fs‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
    intro i
    dsimp only [Fs]
    rw [Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr hH0)]
    apply (inv_mul_le_iff₀ hH0).2
    simpa only [mul_one] using (abs_le_sqrt_sum_sq F i).trans hF
  have hmem (a : GaussFrame) (ha : ‖a‖ ≤ 1) : (Fs,a) ∈ closedBall (0 : X) 1 := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
    exact ⟨hFs,ha⟩
  have hs := (convex_closedBall (0 : X) 1).norm_image_sub_le_of_norm_fderiv_le (C := D')
    (fun x _ => hQ x) (fun x hx => (hD x hx).trans (le_max_right _ _)) (hmem h hh) (hmem g hg)
  rw [show ‖(Fs,g) - (Fs,h)‖ = ‖g-h‖ by simp [Prod.norm_def,max_eq_right (norm_nonneg (g-h))]] at hs
  have hScale : F = H • Fs := by simp [Fs,smul_smul,hH0.ne']
  have hS (j : GaussFrame) : originalUpperCoefficientPullback F j =
      H • originalUpperCoefficientPullback Fs j := by
    conv_lhs => rw [hScale]
    exact map_smul (affineCoefficientMap k ![j 2,j 4,j 5] (originalUpperLinearMatrix j)) H Fs
  rw [hS g,hS h,← smul_sub]
  have hn : (0 : ℝ) ≤ H * D' * ‖g-h‖ := by positivity
  have hcomp (i : MonomialIndex k) :
      |(H • (originalUpperCoefficientPullback Fs g - originalUpperCoefficientPullback Fs h)) i| ≤
        H * D' * ‖g-h‖ := by
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hH0]
    have hi := norm_le_pi_norm (Q (Fs,g) - Q (Fs,h)) i
    rw [Real.norm_eq_abs] at hi
    exact (mul_le_mul_of_nonneg_left (hi.trans hs) hH0.le).trans (by rw [mul_assoc])
  apply (coefficientEuclideanNorm_le_of_component_bound _ _ hn hcomp).trans
  calc
    _ = (Real.sqrt (Fintype.card (MonomialIndex k) : ℝ) * D') * H * ‖g-h‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hH0.le) (norm_nonneg _)

theorem originalGauss_complete_pullback_window (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (F M : CoefficientSpace k) (H e δ : ℝ),
      1 ≤ H → 0 < δ → coefficientEuclideanNorm F ≤ H →
      coefficientEuclideanNorm (F-M) ≤ e →
      ∀ g : GaussFrame, ‖g‖ ≤ 1 → ‖g‖ ≤ δ / (C*H) →
      coefficientEuclideanNorm (originalUpperCoefficientPullback F g) ≤ H + δ ∧
        coefficientEuclideanNorm (originalUpperCoefficientPullback F g - M) ≤ e + δ := by
  obtain ⟨C,hC,hVar⟩ := originalGauss_complete_pullback_variation k
  refine ⟨C,hC,?_⟩
  intro F M H e δ hH hδ hF hM g hg hs
  have hC0 : 0 < C*H := by positivity
  have hzero : originalUpperCoefficientPullback F 0 = F := by
    apply coefficient_ext
    intro x
    rw [originalUpperCoefficientPullback_phase]
    have hZ : (![ (0 : GaussFrame) 2,(0 : GaussFrame) 4,(0 : GaussFrame) 5] : PhysicalSpace) = 0 := by
      ext i
      fin_cases i <;> rfl
    have hx : originalUpperAffineEval 0 x = x := by
      ext i
      fin_cases i <;> simp [originalUpperAffineEval]
    rw [hZ,hx,phase_zero,sub_zero]
  have hv := hVar F H hH hF g 0 hg (by simp)
  rw [hzero,sub_zero] at hv
  have hf : coefficientEuclideanNorm (originalUpperCoefficientPullback F g-F) ≤ δ :=
    hv.trans (by rwa [← le_div_iff₀' hC0])
  have add_le (a b : CoefficientSpace k) :
      coefficientEuclideanNorm (a + b) ≤ coefficientEuclideanNorm a + coefficientEuclideanNorm b := by
    simp only [coefficientEuclideanNorm_eq_norm,map_add]
    exact norm_add_le _ _
  constructor
  · have he : originalUpperCoefficientPullback F g = (originalUpperCoefficientPullback F g-F) + F := by abel
    rw [he]
    exact (add_le _ _).trans (by linarith only [add_le_add hf hF])
  · have he : originalUpperCoefficientPullback F g-M = (originalUpperCoefficientPullback F g-F) + (F-M) := by abel
    rw [he]
    exact (add_le _ _).trans (by linarith only [add_le_add hf hM])

end PaperI
