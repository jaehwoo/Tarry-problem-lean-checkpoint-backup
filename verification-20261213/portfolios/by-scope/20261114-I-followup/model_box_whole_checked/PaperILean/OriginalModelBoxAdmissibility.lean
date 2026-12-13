import PaperILean.OriginalNullModelBoxGeometry
import PaperILean.SectionIntervalTransport
import PaperILean.AugmentedOrbit

/-! Full coefficient and physical transport for the outer windows at I903.
All source translation terms are retained before and after transport. -/

noncomputable section
namespace PaperI
open Matrix

theorem originalUpperLinearMatrix_comp' (g h : Fin 6 → ℝ) :
    originalUpperLinearMatrix (originalUpperAffineComp g h) =
      originalUpperLinearMatrix g * originalUpperLinearMatrix h := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [originalUpperLinearMatrix, originalUpperAffineComp, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

@[simp] theorem originalUpperLinearMatrix_zero' : originalUpperLinearMatrix 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [originalUpperLinearMatrix]

theorem originalUpperLinearMatrix_inverse' (g : Fin 6 → ℝ) :
    originalUpperLinearMatrix (originalUpperAffineInv g) * originalUpperLinearMatrix g = 1 ∧
      originalUpperLinearMatrix g * originalUpperLinearMatrix (originalUpperAffineInv g) = 1 := by
  constructor
  · rw [← originalUpperLinearMatrix_comp', (originalUpperAffineComp_inv g).1,
      originalUpperLinearMatrix_zero']
  · rw [← originalUpperLinearMatrix_comp', (originalUpperAffineComp_inv g).2,
      originalUpperLinearMatrix_zero']

theorem originalUpperCoefficientPullback_identity' {k : ℕ} (F : CoefficientSpace k) :
    originalUpperCoefficientPullback F 0 = F := by
  rw [originalUpperCoefficientPullback, originalUpperLinearMatrix_zero']
  have hz : (![0,0,0] : PhysicalSpace) = 0 := by ext i; fin_cases i <;> rfl
  simpa only [Pi.zero_apply, hz] using affineCoefficientMap_identity k F

theorem originalUpper_directional_covariance {k : ℕ} (F : CoefficientSpace k)
    (g : Fin 6 → ℝ) (u : PhysicalSpace) :
    directionalCoefficientMap k u (originalUpperCoefficientPullback F g) =
      originalUpperCoefficientPullback (directionalCoefficientMap k (originalUpperLinearMatrix g *ᵥ u) F) g := by
  apply coefficient_ext
  intro x
  have h (y : PhysicalSpace) : fderiv ℝ (phase (originalUpperCoefficientPullback F g)) y u =
      fderiv ℝ (phase F) (originalUpperAffineEval g y) (originalUpperLinearMatrix g *ᵥ u) := by
    rw [originalUpperCoefficientPullback, fderiv_phase_affine_apply,
      ← originalUpperAffineEval_eq_affinePoint,
      (hasFDerivAt_phase F (originalUpperAffineEval g y)).fderiv]
    rfl
  have hz : (![g 2,g 4,g 5] : PhysicalSpace) = originalUpperAffineEval g 0 := by
    simp [originalUpperAffineEval]
  rw [phase_directionalCoefficientMap, h, h, originalUpperCoefficientPullback_phase, hz,
    phase_directionalCoefficientMap, phase_directionalCoefficientMap]
  ring

theorem originalUpper_linear_hs_bound (g : Fin 6 → ℝ) (T : ℝ) (hT : 1 ≤ T)
    (hg : ‖g‖ ≤ T) : matrixFullHSNorm (originalUpperLinearMatrix g) ≤ 3*T := by
  have hentries (i j : Fin 3) : |originalUpperLinearMatrix g i j| ≤ T := by
    have hgi (i : Fin 6) : |g i| ≤ T := (norm_le_pi_norm g i).trans hg
    fin_cases i <;> fin_cases j <;> simp [originalUpperLinearMatrix, hT, hT.trans']
    all_goals exact hgi _
  apply (sq_le_sq₀ (matrixFullHSNorm_nonneg _) (by linarith : 0 ≤ 3*T)).mp
  rw [matrixFullHSNorm_sq]
  calc
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, T^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      simpa using (sq_le_sq₀ (abs_nonneg _) (by linarith : 0 ≤ T)).mpr (hentries i j)
    _ = _ := by simp; ring

theorem originalUpper_center_euclidean_bound (g : Fin 6 → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hg : ‖g‖ ≤ T) : physicalEuclideanNorm ![g 2,g 4,g 5] ≤ 3*T := by
  have ht := coordinateL2Norm_le_of_component_bound (![g 2,g 4,g 5] : PhysicalSpace) T hT
    (by intro i; fin_cases i <;> simpa only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] using (norm_le_pi_norm g _).trans hg)
  change physicalEuclideanNorm (![g 2,g 4,g 5] : PhysicalSpace) ≤ _ at ht
  norm_num only [Fintype.card_fin] at ht
  apply ht.trans
  gcongr
  exact (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩

theorem originalUpper_augmented_stop_transport {k : ℕ} (F : CoefficientSpace k)
    (M : Matrix (Fin 3) (Fin 3) ℝ) (g : Fin 6 → ℝ) (a L D : ℝ)
    (hL : 1 ≤ L) (hD : 1 ≤ D)
    (hinv : ∀ G : CoefficientSpace k,
      coefficientEuclideanNorm (originalUpperCoefficientPullback G (originalUpperAffineInv g)) ≤
        L * coefficientEuclideanNorm G)
    (hnorm : matrixFullHSNorm (originalUpperLinearMatrix (originalUpperAffineInv g)) ≤ D)
    (hstop : ∀ u : PhysicalSpace, a^2 * physicalEuclideanNorm u^2 ≤
      coefficientEuclideanNorm (directionalCoefficientMap k u F)^2 +
        physicalEuclideanNorm (M *ᵥ u)^2) (u : PhysicalSpace) :
    (a/(L*D))^2 * physicalEuclideanNorm u^2 ≤
      coefficientEuclideanNorm (directionalCoefficientMap k u (originalUpperCoefficientPullback F g))^2 +
        physicalEuclideanNorm ((M * originalUpperLinearMatrix g) *ᵥ u)^2 := by
  let v := originalUpperLinearMatrix g *ᵥ u
  let G := directionalCoefficientMap k u (originalUpperCoefficientPullback F g)
  have hdir : originalUpperCoefficientPullback G (originalUpperAffineInv g) =
      directionalCoefficientMap k v F := by
    dsimp [G, v]
    rw [originalUpper_directional_covariance, originalUpperCoefficientPullback_comp,
      (originalUpperAffineComp_inv g).2, originalUpperCoefficientPullback_identity']
  have hu : originalUpperLinearMatrix (originalUpperAffineInv g) *ᵥ v = u := by
    dsimp [v]
    rw [Matrix.mulVec_mulVec, (originalUpperLinearMatrix_inverse' g).1, Matrix.one_mulVec]
  have huv : physicalEuclideanNorm u ≤ D * physicalEuclideanNorm v := by
    rw [← hu]
    exact (physicalEuclideanNorm_mulVec_le_fullHS _ v).trans
      (mul_le_mul_of_nonneg_right hnorm (physicalEuclideanNorm_nonneg v))
  have hG : coefficientEuclideanNorm (directionalCoefficientMap k v F) ≤
      L * coefficientEuclideanNorm G := hdir ▸ hinv G
  have hleft : (a / (L*D))^2 * physicalEuclideanNorm u^2 * L^2 ≤
      a^2 * physicalEuclideanNorm v^2 := by
    have h := (sq_le_sq₀ (physicalEuclideanNorm_nonneg u)
      (mul_nonneg (zero_le_one.trans hD) (physicalEuclideanNorm_nonneg v))).mpr huv
    have hL0 : L ≠ 0 := by linarith
    have hD0 : D ≠ 0 := by linarith
    calc
      _ = (a / D)^2 * physicalEuclideanNorm u^2 := by field_simp; ring
      _ ≤ (a / D)^2 * (D*physicalEuclideanNorm v)^2 := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = _ := by field_simp; ring
  have hright : coefficientEuclideanNorm (directionalCoefficientMap k v F)^2 +
      physicalEuclideanNorm (M *ᵥ v)^2 ≤
      (coefficientEuclideanNorm G^2 + physicalEuclideanNorm (M *ᵥ v)^2) * L^2 := by
    have hL2 : 1 ≤ L^2 := one_le_pow₀ hL
    have hh := (sq_le_sq₀ (coefficientEuclideanNorm_nonneg _)
      (mul_nonneg (zero_le_one.trans hL) (coefficientEuclideanNorm_nonneg G))).mpr hG
    nlinarith [mul_le_mul_of_nonneg_right hL2 (sq_nonneg (physicalEuclideanNorm (M *ᵥ v)))]
  have hb := hleft.trans ((hstop v).trans hright)
  rw [← Matrix.mulVec_mulVec]
  exact le_of_mul_le_mul_right hb (by positivity : 0 < L^2)

end PaperI
