import IncPhysSingular
import PaperILean.PreparedBodyNormalization

/-! I1428 and II777. The omitted component is measured in the original
body coordinates. A unit component gives the lower norm, including points
where every other component vanishes. -/
noncomputable section
open Matrix PaperI PaperI.RegularSectionDifferential PaperI.OriginalNets
namespace PaperII.CurveSection

theorem speed_norm {P : ℝ} (hP : 2 ≤ P) (b : ℕ) (x : Fin 6 → ℝ)
    (hu : ∃ i, |x i| = 1) (hb : ∀ i, |x i| ≤ P^b) :
    P^(-((b:ℝ)+2)) ≤ coordinateL2Norm x ∧ coordinateL2Norm x ≤ P^((b:ℝ)+2) := by
  have h1 : 1 ≤ P := by linarith
  have hp : 0 < P := by linarith
  constructor
  · obtain ⟨i,hi⟩ := hu
    refine (Real.rpow_le_one_of_one_le_of_nonpos h1 (by
      linarith [Nat.cast_nonneg (α:=ℝ) b])).trans ?_
    exact hi ▸ (abs_le_sqrt_sum_sq x i)
  · rw [Real.rpow_add hp,Real.rpow_natCast,Real.rpow_two]
    apply le_of_sq_le_sq _ (by positivity)
    rw [coordinateL2Norm_sq,mul_pow]
    have h4 : (6:ℝ) ≤ (P^2)^2 := by
      have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hP 2
      exact le_trans (by norm_num : (6:ℝ) ≤ ((2:ℝ)^2)^2)
        (pow_le_pow_left₀ (by norm_num) h2 2)
    calc
      _ ≤ ∑ _i : Fin 6, (P^b)^2 := Finset.sum_le_sum fun i _ =>
        by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb i) 2
      _ = (P^b)^2 * 6 := by simp [mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)

theorem shape_order {L : ℝ} {hL : 0 < L} (d : CoarseShapeIndex L hL) :
    Monotone d.val := by
  obtain ⟨h01,h12,_⟩ := coarseDyadicShapes_admissible L hL d.val d.property
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact le_rfl | exact h01 | exact h12 | exact h01.trans h12 | exact False.elim (by revert hij; decide)

theorem stop_scale {k : ℕ} {P : ℝ} {w : ℕ} {S : AugmentedState k}
    (hP : 2 ≤ P) (h : AugmentedTranslationStopped (P^w) S) :
    ∀ u : PhysicalSpace, (P^(-(w:ℝ)))^2 * physicalEuclideanNorm u ^ 2 ≤
      coefficientEuclideanNorm (directionalCoefficientMap k u S.1) ^ 2 +
      physicalEuclideanNorm (S.2.2 *ᵥ u) ^ 2 := by
  intro u
  rw [Real.rpow_neg (by linarith : 0 ≤ P),Real.rpow_natCast,inv_pow]
  simpa only [_root_.zpow_neg,_root_.zpow_ofNat] using h.2 u

#print axioms speed_norm
#print axioms shape_order
#print axioms stop_scale
end PaperII.CurveSection
