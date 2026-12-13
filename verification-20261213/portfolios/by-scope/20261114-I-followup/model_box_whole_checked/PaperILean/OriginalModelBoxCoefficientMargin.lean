import PaperILean.OriginalModelBoxAdmissibility
import PaperILean.OriginalHaarOrbitBody

/-! Lipschitz coefficient pullback by the small real normal shear and
translation. The finite-dimensional estimate controls every coefficient. -/

noncomputable section
namespace PaperI
open Set Metric Matrix
open scoped BigOperators

private def originalBasisCoefficient (k : ℕ) (a : MonomialIndex k) : CoefficientSpace k := by
  classical
  exact fun j => if j = a then 1 else 0

private theorem originalCoefficient_basis_sum {k : ℕ} (F : CoefficientSpace k) :
    F = ∑ a, F a • originalBasisCoefficient k a := by
  classical
  ext j
  simp [originalBasisCoefficient, Finset.sum_apply, Pi.smul_apply]

theorem originalUpperCoefficientPullback_near_identity (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (F : CoefficientSpace k) (h : Fin 6 → ℝ), ‖h‖ ≤ 1 →
      coefficientEuclideanNorm (originalUpperCoefficientPullback F h - F) ≤
        C*‖h‖*coefficientEuclideanNorm F := by
  classical
  let A := MonomialIndex k
  let W : (A × A) → (Fin 6 → ℝ) → ℝ := fun ab g =>
    originalUpperCoefficientPullback (originalBasisCoefficient k ab.1) g ab.2
  have hW (a : A × A) : ContDiff ℝ 2 (W a) := by
    exact (ContinuousLinearMap.proj a.2).contDiff.comp
      ((OriginalHaarOrbitBody.contDiff_orbit (originalBasisCoefficient k a.1)).of_le (by simp))
  let D : Set (Fin 6 → ℝ) := closedBall 0 1
  have hD : IsCompact D := isCompact_closedBall _ _
  have K (a : A × A) : ∃ C : ℝ, ∀ g ∈ D, ‖fderiv ℝ (W a) g‖ ≤ C := by
    apply hD.exists_bound_of_continuousOn
    exact ((hW a).fderiv_right (m := 1) (by norm_num)).continuous.continuousOn
  choose C0 hC0 using K
  let L : ℝ := 1+∑ a : A × A, |C0 a|
  have hL : 1 ≤ L := by
    dsimp [L]
    have h : 0 ≤ ∑ a : A × A, |C0 a| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  have hCL (ab : A × A) : C0 ab ≤ L := by
    have h := Finset.single_le_sum (fun a (_ : a ∈ Finset.univ) => abs_nonneg (C0 a))
      (Finset.mem_univ ab)
    have ha := le_abs_self (C0 ab)
    dsimp [L]
    linarith
  let K : ℝ := (1+Fintype.card A)*L
  let C : ℝ := (1+Real.sqrt (Fintype.card A))*K
  have hcard : 0 ≤ (Fintype.card A : ℝ) := Nat.cast_nonneg _
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le (by linarith) hL
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (by have := Real.sqrt_nonneg (Fintype.card A); linarith) hK
  refine ⟨C,hC,?_⟩
  intro F g hg
  have hb0 : 0 ≤ K*‖g‖*coefficientEuclideanNorm F :=
    mul_nonneg (mul_nonneg (zero_le_one.trans hK) (norm_nonneg _)) (coefficientEuclideanNorm_nonneg _)
  have hgD : g ∈ D := by simpa [D, Metric.mem_closedBall] using hg
  have h0D : (0 : Fin 6 → ℝ) ∈ D := by simp [D]
  have hWg (a : A × A) : |W a g-W a 0| ≤ L*‖g‖ := by
    have hb := (convex_closedBall (0 : Fin 6 → ℝ) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun p _ => (hW a).differentiable (by norm_num) p)
      (fun p hp => (hC0 a p hp).trans (hCL a)) h0D hgD
    simpa [Real.norm_eq_abs] using hb
  have hcoord (a : A) : |(originalUpperCoefficientPullback F g - F) a| ≤
      K*‖g‖*coefficientEuclideanNorm F := by
    have he : (originalUpperCoefficientPullback F g - F) a =
        ∑ b : A, F b * (W (b,a) g-W (b,a) 0) := by
      have heval (u : Fin 6 → ℝ) : originalUpperCoefficientPullback F u a =
          ∑ b : A, F b * W (b,a) u := by
        conv_lhs => rw [originalCoefficient_basis_sum F]
        simp [originalUpperCoefficientPullback, map_sum, LinearMap.map_smul, Finset.sum_apply,
          Pi.smul_apply, W]
        rfl
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [← heval g, ← heval 0, originalUpperCoefficientPullback_identity']
    rw [he]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _b : A, coefficientEuclideanNorm F * (L*‖g‖) := by
        apply Finset.sum_le_sum
        intro b _
        rw [abs_mul]
        exact mul_le_mul (abs_le_sqrt_sum_sq F b) (hWg (b,a)) (abs_nonneg _)
          (coefficientEuclideanNorm_nonneg _)
      _ = (Fintype.card A : ℝ)*(coefficientEuclideanNorm F * (L*‖g‖)) := by simp
      _ ≤ _ := by
        dsimp [K]
        calc
          _ ≤ (1+Fintype.card A)*(coefficientEuclideanNorm F * (L*‖g‖)) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (coefficientEuclideanNorm_nonneg _)
              (mul_nonneg (zero_le_one.trans hL) (norm_nonneg _)))
          _ = _ := by ring
  apply (coefficientEuclideanNorm_le_of_component_bound _ _ hb0 hcoord).trans
  calc
    _ ≤ (1+Real.sqrt (Fintype.card A)) * (K*‖g‖*coefficientEuclideanNorm F) :=
      mul_le_mul_of_nonneg_right (by linarith) hb0
    _ = _ := by dsimp [C]; ring

end PaperI
