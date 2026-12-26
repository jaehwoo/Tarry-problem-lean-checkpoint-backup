import PaidSetup

/-! II5158. A coefficient box at the original physical anchor using the
same parameter as at the stopped RQ state. The exponent is fixed by k. -/
noncomputable section
open PaperI PaperI.RegularSectionDifferential PaperI.OriginalNets MeasureTheory
open scoped Classical ENNReal Matrix Matrix.L2OpNorm
namespace PaperII.LowDegrees

theorem anchor_box (k : ℕ) :
    ∃ t : ℕ, ∀ P : ℝ, 2 ≤ P → ∃ W : Set (CoefficientSpace k),
      MeasurableSet W ∧ coefficientMeasure k W ≤ ENNReal.ofReal (P^t) ∧
      ∀ {ℓ : Fin 3 → ℝ} {c : PhysicalSpace} {B : Matrix (Fin 3) (Fin 3) ℝ}
        {g : Gp} {A : Matrix (Fin 3) (Fin 3) ℝ}, IncFrame.Data ℓ c B g A →
        ∀ F : CoefficientSpace k, AugmentedTranslationStopped P
          (augmentedPullback (FollowLabel.diagonalState ℓ F) g) →
          affineCoefficientMap k c B F ∈ W := by
  obtain ⟨C,hC,pull⟩ := bounded_centeredCoefficient_pullback k 2 (by norm_num)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2*C) (by norm_num : (1:ℝ) < 2)
  refine ⟨(n+1)*Fintype.card (MonomialIndex k),?_⟩
  intro P hP
  have hP0 : 0 ≤ P := by linarith
  have hC0 : 0 ≤ C := by linarith
  refine ⟨Set.Icc (fun _ => -(C*P)) (fun _ => C*P),measurableSet_Icc,?_,?_⟩
  · rw [coefficientMeasure_eq_volume, Real.volume_Icc_pi]
    simp only [sub_neg_eq_add, Finset.prod_const,Finset.card_univ]
    rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ C*P+C*P),pow_mul]
    apply ENNReal.ofReal_le_ofReal
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [pow_succ,← two_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hn.le.trans (pow_le_pow_left₀ (by norm_num) hP n)) hP0
  intro ℓ c B g A hf F hs
  rw [hf.state] at hs
  let S : AugmentedState k := (affineCoefficientMap k c (B*A⁻¹) F,c,B*A⁻¹)
  have hn : coefficientEuclideanNorm S.1 ≤ P := by
    refine le_trans ?_ (show augmentedStateNorm S ≤ P from hs.1)
    apply le_of_sq_le_sq _ (augmentedStateNorm_nonneg _)
    rw [augmentedStateNorm_sq_eq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hb := pull A S.1 (fun v =>
    (physicalEuclideanNorm_mulVec_le_opNorm A v).trans
      (mul_le_mul_of_nonneg_right hf.norm (physicalEuclideanNorm_nonneg v)))
  have h := hb.trans (mul_le_mul_of_nonneg_left hn hC0)
  change coefficientEuclideanNorm
    (affineCoefficientMap k 0 A (affineCoefficientMap k c (B*A⁻¹) F)) ≤ C*P at h
  rw [affineCoefficientMap_comp,Matrix.mulVec_zero,add_zero,Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hf.det),Matrix.mul_one] at h
  have hcoord (i : MonomialIndex k) :=
    abs_le.mp ((abs_le_sqrt_sum_sq (affineCoefficientMap k c B F) i).trans h)
  exact ⟨fun i => (hcoord i).1,fun i => (hcoord i).2⟩

#print axioms anchor_box
end PaperII.LowDegrees
