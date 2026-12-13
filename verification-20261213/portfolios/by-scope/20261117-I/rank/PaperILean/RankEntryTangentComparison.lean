import PaperILean.RankEntryActualGraph
import PaperILean.OriginalNormalJetCalculus
import PaperILean.GaussNullChartSplit

/-! The two actual tangent shears are normal-derivative quotients.
They are compared at the model's own root and the phase's own moved root. -/

namespace PaperI.RankEntryTangentComparison

open Set RankEntryActualAxis

def eX : PhysicalSpace := ![1,0,0]
def eY : PhysicalSpace := ![0,1,0]
def eZ : PhysicalSpace := ![0,0,1]

private theorem axis_hasDerivAt (u : ℝ) : HasDerivAt axis eX u := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hasDerivAt_id u
  · exact hasDerivAt_const u 0
  · exact hasDerivAt_const u 0

theorem actual_pivot_eq_partial {k : ℕ} (F : CoefficientSpace k) (n : ℕ) (u : ℝ) :
    fderiv ℝ (originalNormalPhase F n) (axis u) eX = originalNormalPhase F (n+1) (axis u) := by
  have h := (((originalNormalPhase_contDiff F n 1).differentiable (by norm_num)).differentiableAt
    (x := axis u)).hasFDerivAt.comp_hasDerivAt u (axis_hasDerivAt u)
  exact h.unique (originalNormalPhase_axis_hasDerivAt F n u 0 0)

noncomputable def tangentSlope {k : ℕ} (F : CoefficientSpace k) (n : ℕ)
    (u : ℝ) (e : PhysicalSpace) : ℝ :=
  -(fderiv ℝ (originalNormalPhase F n) (axis u)) e / originalNormalPhase F (n+1) (axis u)

private theorem physicalNorm_axis (u : ℝ) : physicalEuclideanNorm (axis u) = |u| := by
  simp [physicalEuclideanNorm, coordinateL2Norm, axis, Fin.sum_univ_three, Real.sqrt_sq_eq_abs]

private theorem eX_norm : ‖eX‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  fin_cases i <;> simp [eX]

private theorem quotient_difference {a b p q κ : ℝ} (hκ : 0 < κ) (hp : κ ≤ |p|) (hq : κ ≤ |q|) :
    |(-a/p)-(-b/q)| ≤ |a-b|/κ + |b| * |p-q| / (κ*κ) := by
  have hp0 : p ≠ 0 := abs_pos.mp (hκ.trans_le hp)
  have hq0 : q ≠ 0 := abs_pos.mp (hκ.trans_le hq)
  rw [show (-a/p)-(-b/q) = -(a-b)/p + b*(p-q)/(p*q) by field_simp; ring]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_neg,abs_div,abs_mul b,abs_mul p]
  exact add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) hκ hp)
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul hp hq hκ.le (abs_nonneg _)))

theorem complete_moved_norm_gradient_comparison (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (F G : CoefficientSpace k) (n : ℕ), n+2 ≤ k →
      ∀ u v R : ℝ, 1 ≤ R → |u| ≤ R → |v| ≤ R →
        ‖fderiv ℝ (originalNormalPhase F n) (axis v)-fderiv ℝ (originalNormalPhase G n) (axis u)‖ ≤
          C*R^k*(coefficientEuclideanNorm (F-G)+coefficientEuclideanNorm G*|v-u|) ∧
        ‖fderiv ℝ (originalNormalPhase G n) (axis u)‖ ≤ C*R^k*coefficientEuclideanNorm G := by
  obtain ⟨Cj,hCj,hjets⟩ := GaussNull.coefficient_normal_jet_bounds k
  obtain ⟨Cd,hCd,hdefects⟩ := GaussNull.coefficient_normal_jet_defect k
  let C := max Cj Cd
  refine ⟨C,hCj.trans (le_max_left _ _),?_⟩
  intro F G n hn u v R hR hu hv
  let D := fun x => fderiv ℝ (originalNormalPhase G n) x
  have hD : Differentiable ℝ D :=
    ((originalNormalPhase_contDiff G n 2).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hu' : u ∈ Icc (-R) R := abs_le.mp hu
  have hv' : v ∈ Icc (-R) R := abs_le.mp hv
  have hDvar : ‖D (axis v)-D (axis u)‖ ≤ (Cj*R^k*coefficientEuclideanNorm G)*‖v-u‖ := by
    refine (convex_Icc (-R) R).norm_image_sub_le_of_norm_deriv_le
      (f := fun t => D (axis t)) (C := Cj*R^k*coefficientEuclideanNorm G)
      (fun t _ => ((hD.differentiableAt (x := axis t)).hasFDerivAt.comp_hasDerivAt t
        (axis_hasDerivAt t)).differentiableAt) ?_ hu' hv'
    intro t ht
    change ‖deriv (D ∘ axis) t‖ ≤ _
    rw [((hD.differentiableAt (x := axis t)).hasFDerivAt.comp_hasDerivAt t (axis_hasDerivAt t)).deriv]
    have h₀ := (hjets R hR G (axis t) (by rw [physicalNorm_axis]; exact abs_le.mpr ht) n hn).2
    calc
      _ ≤ ‖fderiv ℝ D (axis t)‖ * ‖eX‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := by
        simpa using mul_le_mul h₀ eX_norm (norm_nonneg _) (by
          have := coefficientEuclideanNorm_nonneg G
          positivity)
  have hp := (hdefects R hR F G (axis v) (by rwa [physicalNorm_axis]) n hn).1
  have hDnorm := (hjets R hR G (axis u) (by rwa [physicalNorm_axis]) n hn).1
  have hc1 : 0 ≤ C*R^k := by dsimp [C]; positivity
  have hF0 := coefficientEuclideanNorm_nonneg (F-G)
  have hG0 := coefficientEuclideanNorm_nonneg G
  constructor
  · have heq : fderiv ℝ (originalNormalPhase F n) (axis v)-D (axis u) =
        (fderiv ℝ (originalNormalPhase F n) (axis v)-D (axis v)) + (D (axis v)-D (axis u)) := by abel
    change ‖fderiv ℝ (originalNormalPhase F n) (axis v)-D (axis u)‖ ≤ _
    rw [heq]
    calc
      _ ≤ ‖fderiv ℝ (originalNormalPhase F n) (axis v)-D (axis v)‖ + ‖D (axis v)-D (axis u)‖ := norm_add_le _ _
      _ ≤ (Cd*R^k)*coefficientEuclideanNorm (F-G) + (Cj*R^k*coefficientEuclideanNorm G)*‖v-u‖ := add_le_add hp hDvar
      _ ≤ (C*R^k)*coefficientEuclideanNorm (F-G) + (C*R^k*coefficientEuclideanNorm G)*‖v-u‖ := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hF0
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (le_max_left _ _) (by positivity)) hG0) (norm_nonneg _)
      _ = _ := by rw [Real.norm_eq_abs]; ring
  · exact hDnorm.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hG0)

private theorem abs_clm_apply_le (D : PhysicalSpace →L[ℝ] ℝ) (e : PhysicalSpace) (he : ‖e‖ ≤ 1) :
    |D e| ≤ ‖D‖ := by
  simpa only [Real.norm_eq_abs,mul_one] using (D.le_opNorm e).trans
    (mul_le_mul_of_nonneg_left he (norm_nonneg D))

theorem slope_comparison {k : ℕ} (F G : CoefficientSpace k) (n : ℕ) (u v κ L M : ℝ)
    (hκ : 0 < κ)
    (hp : κ ≤ |originalNormalPhase F (n+1) (axis v)|)
    (hq : κ ≤ |originalNormalPhase G (n+1) (axis u)|)
    (hL : ‖fderiv ℝ (originalNormalPhase F n) (axis v)-fderiv ℝ (originalNormalPhase G n) (axis u)‖ ≤ L)
    (hM : ‖fderiv ℝ (originalNormalPhase G n) (axis u)‖ ≤ M) (e : PhysicalSpace) (he : ‖e‖ ≤ 1) :
    |tangentSlope F n v e - tangentSlope G n u e| ≤ L/κ + M*L/(κ*κ) := by
  let A := fderiv ℝ (originalNormalPhase F n) (axis v)
  let B := fderiv ℝ (originalNormalPhase G n) (axis u)
  have hxy : |A e-B e| ≤ L := (abs_clm_apply_le (A-B) e he).trans hL
  have hpq : |originalNormalPhase F (n+1) (axis v)-originalNormalPhase G (n+1) (axis u)| ≤ L := by
    rw [← actual_pivot_eq_partial, ← actual_pivot_eq_partial]
    exact (abs_clm_apply_le (A-B) eX eX_norm).trans hL
  have hb : |B e| ≤ M := (abs_clm_apply_le B e he).trans hM
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hb
  refine (quotient_difference hκ hp hq).trans ?_
  apply add_le_add (div_le_div_of_nonneg_right hxy hκ.le)
  exact div_le_div_of_nonneg_right (mul_le_mul hb hpq (abs_nonneg _) hM0) (by positivity)

end PaperI.RankEntryTangentComparison
