import PaidFourCompact

/-! II5150–5152. The coordinate bound only needs the first clause of
augmented stopping. Restricting to a selected subfamily requires no
control of the representatives outside that subfamily. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.RegularCorrectionPacking PaperI.GlobalChart
open PaperI.RegularSectionDifferential
open scoped Classical Matrix Matrix.L2OpNorm
namespace PaperII.LowDegrees

theorem compact_active {κ ρ : Type} [Fintype κ] (q : κ → ρ) (g : κ → Gp) (b : ρ) (t : ℕ)
    {P Λ : ℝ} (hP : 2 ≤ P) (hΛ : 0 ≤ Λ) (hp : BinPacking q g Finset.univ Λ 24)
    (J : Finset κ) (hg : ∀ j ∈ J, q j = b ∧ ‖g j‖ ≤ P^t) :
    (J.card : ℝ) ≤ P^((7+t*4)*24) * Λ := by
  have h1 : 1 ≤ P := by linarith
  have h0 : 0 < P := by linarith
  have hR : 2 ≤ P^(7+t*4) :=
    hP.trans (le_self_pow₀ h1 (by omega))
  have hx : 72*(P^t)^4 ≤ P^(7+t*4) := by
    rw [pow_add,pow_mul]
    exact mul_le_mul_of_nonneg_right
      ((by norm_num : (72:ℝ) ≤ 2^7).trans (pow_le_pow_left₀ (by norm_num) hP _))
      (by positivity)

  by_cases hz : J.Nonempty
  · obtain ⟨z,hz⟩ := hz
    rw [pow_mul P (7+t*4) 24,mul_comm]
    refine le_trans ?_ (hp z (Finset.mem_univ _) _ hR)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hg j hj).1.trans (hg z hz).1.symm,
      (compact_relative (one_le_pow₀ h1) (hg z hz).2 (hg j hj).2).trans hx⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hz,Finset.card_empty,Nat.cast_zero]
    positivity

theorem stopped_gp {k : ℕ} (F : CoefficientSpace k) (ℓ : Fin 3 → ℝ) (g : Gp)
    (a : ℕ) {P : ℝ} (hP : 2 ≤ P) (hl : ∀ i, P^(-(a:ℝ)) ≤ ℓ i)
    (hs : AugmentedTranslationStopped P (augmentedPullback (FollowLabel.diagonalState ℓ F) g)) :
    ‖g‖ ≤ P^(a+1) := by
  have hp : 0 < P := by linarith
  let S := augmentedPullback (FollowLabel.diagonalState ℓ F) g
  have hS : S.2 =
      (Matrix.diagonal ℓ *ᵥ ![g 2,g 4,g 5], Matrix.diagonal ℓ * originalUpperLinearMatrix g) := by
    simp only [S,augmentedPullback,physicalPullback,FollowLabel.diagonalState,zero_add]
  have hb (r : AugmentedCoordinateIndex k) : |augmentedStateCoordinates k S r| ≤ P :=
    (abs_le_sqrt_sum_sq (augmentedStateCoordinates k S) r).trans hs.1
  have step (i : Fin 3) (x : ℝ) (h : |ℓ i * x| ≤ P) : |x| ≤ P^(a+1) := by
    have hi := hl i
    rw [Real.rpow_neg hp.le,Real.rpow_natCast] at hi
    rw [abs_mul, abs_of_pos ((inv_pos.mpr (pow_pos hp a)).trans_le hi)] at h
    rw [pow_succ]
    exact (inv_mul_le_iff₀ (pow_pos hp a)).mp
      ((mul_le_mul_of_nonneg_right hi (abs_nonneg x)).trans h)
  have hc (i : Fin 3) : |(![g 2,g 4,g 5] : PhysicalSpace) i| ≤ P^(a+1) := by
    apply step i
    have h : |S.2.1 i| ≤ P := hb (.inr (.inl i))
    rw [hS] at h
    simpa [Matrix.mulVec, dotProduct, Matrix.diagonal] using h
  have hm (i j : Fin 3) : |originalUpperLinearMatrix g i j| ≤ P^(a+1) := by
    apply step i
    have h : |S.2.2 i j| ≤ P := hb (.inr (.inr (i,j)))
    rw [hS] at h
    simpa [Matrix.mul_apply, Matrix.diagonal] using h
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ P^(a+1))).mpr
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact hm 0 1
  · exact hm 0 2
  · exact hc 0
  · exact hm 1 2
  · exact hc 1
  · exact hc 2

#print axioms compact_active
#print axioms stopped_gp
end PaperII.LowDegrees
