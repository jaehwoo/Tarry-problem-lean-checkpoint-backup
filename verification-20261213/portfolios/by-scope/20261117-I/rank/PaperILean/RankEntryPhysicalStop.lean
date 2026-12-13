import PaperILean.OriginalGaussOuterTests
import PaperILean.OriginalModelBoxAdmissibility
import PaperILean.OriginalModelBoxTheorem

/-! Transport both the complete augmented norm and the physical part of the
original translation stop through the actual allowed normalizer. -/

namespace PaperI.RankEntryPhysicalStop

open scoped Matrix

private theorem state_components {k : ℕ} (S : AugmentedState k) :
    coefficientEuclideanNorm S.1 ≤ augmentedStateNorm S ∧
      physicalEuclideanNorm S.2.1 ≤ augmentedStateNorm S ∧
      matrixFullHSNorm S.2.2 ≤ augmentedStateNorm S := by
  have he : augmentedStateNorm S^2 = coefficientEuclideanNorm S.1^2+
      physicalEuclideanNorm S.2.1^2+matrixFullHSNorm S.2.2^2 := by
    rw [augmentedStateNorm_sq,matrixFullHSNorm_sq,physicalEuclideanNorm,coordinateL2Norm_sq]
  constructor
  · apply (sq_le_sq₀ (coefficientEuclideanNorm_nonneg _) (augmentedStateNorm_nonneg _)).mp
    rw [he]
    nlinarith [sq_nonneg (physicalEuclideanNorm S.2.1),sq_nonneg (matrixFullHSNorm S.2.2)]
  · constructor
    · apply (sq_le_sq₀ (physicalEuclideanNorm_nonneg _) (augmentedStateNorm_nonneg _)).mp
      rw [he]
      nlinarith [sq_nonneg (coefficientEuclideanNorm S.1),sq_nonneg (matrixFullHSNorm S.2.2)]
    · apply (sq_le_sq₀ (matrixFullHSNorm_nonneg _) (augmentedStateNorm_nonneg _)).mp
      rw [he]
      nlinarith [sq_nonneg (coefficientEuclideanNorm S.1),sq_nonneg (physicalEuclideanNorm S.2.1)]

private theorem state_norm_upper {k : ℕ} (S : AugmentedState k) :
    augmentedStateNorm S ≤ coefficientEuclideanNorm S.1+physicalEuclideanNorm S.2.1+matrixFullHSNorm S.2.2 := by
  have hF := coefficientEuclideanNorm_nonneg S.1
  have hq := physicalEuclideanNorm_nonneg S.2.1
  have hM := matrixFullHSNorm_nonneg S.2.2
  apply (sq_le_sq₀ (augmentedStateNorm_nonneg _) (by positivity)).mp
  rw [augmentedStateNorm_sq]
  have hq' : (∑ i, S.2.1 i^2) = physicalEuclideanNorm S.2.1^2 := by
    rw [physicalEuclideanNorm,coordinateL2Norm_sq]
  have hM' : (∑ i, ∑ j, S.2.2 i j^2) = matrixFullHSNorm S.2.2^2 :=
    (matrixFullHSNorm_sq _).symm
  rw [hq',hM']
  nlinarith only [mul_nonneg hF hq,mul_nonneg hF hM,mul_nonneg hq hM]

theorem complete_original_stop_after_normalizer (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (P T : ℝ), 2 ≤ P → 1 ≤ T →
      ∀ (S : AugmentedState k) (g : Fin 6 → ℝ), AugmentedTranslationStopped P S →
        ‖g‖ ≤ T → ‖originalUpperAffineInv g‖ ≤ T →
        let V := C*(3*(1+T))^(2*k)
        let W := P*(V+1+6*T)*(V*(3*T))
        AugmentedTranslationStopped W (originalGaussAugmentedPullback S.1 S.2.1 S.2.2 g) := by
  obtain ⟨C,hC,hPull⟩ := originalUpperCoefficient_polynomial_bound k
  refine ⟨C,hC,?_⟩
  intro P T hP hT S g hS hg hgi
  dsimp only
  let V := C*(3*(1+T))^(2*k)
  let U := originalGaussAugmentedPullback S.1 S.2.1 S.2.2 g
  let W := P*(V+1+6*T)*(V*(3*T))
  have hP0 : 0 < P := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hV : 1 ≤ V := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by linarith))
  have hV0 : 0 ≤ V := by linarith
  have hW0 : 0 < W := by dsimp [W]; positivity
  obtain ⟨hF,hq,hM⟩ := state_components S
  have hF' : coefficientEuclideanNorm U.1 ≤ V*P := (hPull T hT0 S.1 g hg).trans
    (mul_le_mul_of_nonneg_left (hF.trans hS.1) hV0)
  have hq' : physicalEuclideanNorm U.2.1 ≤ P+P*(3*T) := by
    have htriangle (a b : PhysicalSpace) : physicalEuclideanNorm (a+b) ≤ physicalEuclideanNorm a+physicalEuclideanNorm b := by
      simp only [physicalEuclideanNorm,coordinateL2Norm_eq_norm,map_add]
      exact norm_add_le _ _
    apply (htriangle _ _).trans
    apply add_le_add (hq.trans hS.1)
    exact (physicalEuclideanNorm_mulVec_le_fullHS _ _).trans
      (mul_le_mul (hM.trans hS.1) (originalUpper_center_euclidean_bound g T hT0 hg)
        (physicalEuclideanNorm_nonneg _) hP0.le)
  have hM' : matrixFullHSNorm U.2.2 ≤ P*(3*T) := by
    exact (SectionIntervalTransport.matrixFullHSNorm_mul_le _ _).trans
      (mul_le_mul (hM.trans hS.1) (originalUpper_linear_hs_bound g T hT hg)
        (matrixFullHSNorm_nonneg _) hP0.le)
  have hD : 1 ≤ 3*T := by linarith
  have hVD : 1 ≤ V*(3*T) := one_le_mul_of_one_le_of_one_le hV hD
  have hWP : P*(V*(3*T)) ≤ W := by
    dsimp [W]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact le_mul_of_one_le_right hP0.le (by linarith)
  have hWnorm : augmentedStateNorm U ≤ W := by
    calc
      _ ≤ (V*P)+(P+P*(3*T))+P*(3*T) := (state_norm_upper U).trans (add_le_add (add_le_add hF' hq') hM')
      _ = P*(V+1+6*T) := by ring
      _ ≤ W := le_mul_of_one_le_right (by positivity) hVD
  refine ⟨hWnorm,?_⟩
  intro w
  have hStop (u : PhysicalSpace) : (P⁻¹)^2 * physicalEuclideanNorm u^2 ≤
      coefficientEuclideanNorm (directionalCoefficientMap k u S.1)^2 + physicalEuclideanNorm (S.2.2 *ᵥ u)^2 := by
    simpa only [zpow_neg,zpow_ofNat,inv_pow] using hS.2 u
  have hb := originalUpper_augmented_stop_transport S.1 S.2.2 g P⁻¹ V (3*T) hV hD
    (fun F => hPull T hT0 F _ hgi) (originalUpper_linear_hs_bound _ _ hT hgi) hStop w
  have hh : W⁻¹ ≤ P⁻¹/(V*(3*T)) := by
    rw [div_eq_mul_inv,←mul_inv]
    exact (inv_le_inv₀ hW0 (by positivity)).mpr hWP
  have hsq := (sq_le_sq₀ (by positivity : 0 ≤ W⁻¹) (by positivity)).mpr hh
  rw [zpow_neg,zpow_ofNat,← inv_pow]
  exact (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans hb

end PaperI.RankEntryPhysicalStop
