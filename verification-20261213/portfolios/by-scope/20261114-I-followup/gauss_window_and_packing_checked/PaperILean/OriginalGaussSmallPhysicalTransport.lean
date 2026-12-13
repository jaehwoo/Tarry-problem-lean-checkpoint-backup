import PaperILean.OriginalGaussCoefficientMargin
import PaperILean.OriginalModelBoxAdmissibility
import PaperILean.OrderedSingularComparison

/-! Near-identity Gauss frame transport. The estimate converges to the
identity bound as the relative frame tends to zero. It retains every
original singular value and the actual augmented translation inequality. -/
noncomputable section
namespace PaperI
open scoped Matrix BigOperators

private theorem gaussPhysicalNorm_add (x y : PhysicalSpace) :
    physicalEuclideanNorm (x+y) ≤ physicalEuclideanNorm x + physicalEuclideanNorm y := by
  simp only [physicalEuclideanNorm,coordinateL2Norm_eq_norm,map_add]
  exact norm_add_le _ _

private theorem gaussUpper_errorHS (g : Fin 6 → ℝ) (ε : ℝ) (hε : 0 ≤ ε) (hg : ‖g‖ ≤ ε) :
    matrixFullHSNorm (originalUpperLinearMatrix g - 1) ≤ 3*ε ∧
    matrixFullHSNorm ((originalUpperLinearMatrix g - 1)ᵀ) ≤ 3*ε := by
  have hentry (i j : Fin 3) : |(originalUpperLinearMatrix g-1) i j| ≤ ε := by
    have hgi (i : Fin 6) : |g i| ≤ ε := (norm_le_pi_norm g i).trans hg
    fin_cases i <;> fin_cases j <;> simp [originalUpperLinearMatrix,Matrix.one_apply,hε] <;>
      apply hgi
  have haux (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : ∀ i j, |M i j| ≤ ε) :
      matrixFullHSNorm M ≤ 3*ε := by
    apply (sq_le_sq₀ (matrixFullHSNorm_nonneg _) (by positivity)).mp
    rw [matrixFullHSNorm_sq]
    calc
      _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ε^2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hε).mpr (hM i j)
      _ = _ := by simp; ring
  exact ⟨haux _ hentry,haux _ (fun i j => hentry j i)⟩

theorem originalGauss_upper_linear_near_identity (g : Fin 6 → ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (hg : ‖g‖ ≤ ε) (u : PhysicalSpace) :
    physicalEuclideanNorm (originalUpperLinearMatrix g *ᵥ u) ≤
      (1+3*ε)*physicalEuclideanNorm u ∧
    physicalEuclideanNorm ((originalUpperLinearMatrix g)ᵀ *ᵥ u) ≤
      (1+3*ε)*physicalEuclideanNorm u := by
  obtain ⟨h1,h2⟩ := gaussUpper_errorHS g ε hε hg
  have ht (M : Matrix (Fin 3) (Fin 3) ℝ) (hm : matrixFullHSNorm (M-1) ≤ 3*ε) :
      physicalEuclideanNorm (M *ᵥ u) ≤ (1+3*ε)*physicalEuclideanNorm u := by
    have hE : M *ᵥ u = u + (M-1) *ᵥ u := by
      rw [Matrix.sub_mulVec,Matrix.one_mulVec]
      abel
    rw [hE]
    calc
      _ ≤ physicalEuclideanNorm u + physicalEuclideanNorm ((M-1) *ᵥ u) :=
        gaussPhysicalNorm_add _ _
      _ ≤ physicalEuclideanNorm u + 3*ε*physicalEuclideanNorm u := by
        apply add_le_add_left
        exact (physicalEuclideanNorm_mulVec_le_fullHS _ _).trans
          (mul_le_mul_of_nonneg_right hm (physicalEuclideanNorm_nonneg _))
      _ = _ := by ring
  refine ⟨ht _ h1,ht _ ?_⟩
  simpa only [Matrix.transpose_sub,Matrix.transpose_one] using h2

theorem originalGauss_small_physical_transport (q : PhysicalSpace) (B C : PositiveFrame)
    (g : Fin 6 → ℝ) (ε : ℝ) (hε : 0 ≤ ε) (hg : ‖g‖ ≤ ε)
    (e f : Fin 3 → ℝ)
    (hC : C.val = B.val * originalUpperLinearMatrix g)
    (he : HasFrameSingularValues B e) (hf : HasFrameSingularValues C f)
    (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) (hf01 : f 0 ≤ f 1) (hf12 : f 1 ≤ f 2) :
    physicalEuclideanNorm (q + B.val *ᵥ ![g 2,g 4,g 5]) ≤
      physicalEuclideanNorm q + 3*ε*matrixFullHSNorm B.val ∧
    C.val.det = B.val.det ∧
    ∀ i, e i/(1+3*ε*(1+ε)^2) ≤ f i ∧ f i ≤ (1+3*ε)*e i := by
  have hgi := originalUpperAffineInv_norm_bound g ε hε hg
  have hB : B.val = C.val * originalUpperLinearMatrix (originalUpperAffineInv g) := by
    rw [hC,Matrix.mul_assoc,(originalUpperLinearMatrix_inverse' g).2,Matrix.mul_one]
  have hu := ordered_frame_singular_values_le_of_transpose_norm B C e f
    he hf he01 he12 hf01 hf12 (1+3*ε) (by positivity) (by
      intro u
      rw [hC,Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
      exact (originalGauss_upper_linear_near_identity g ε hε hg _).2)
  have hl := ordered_frame_singular_values_le_of_transpose_norm C B f e
    hf he hf01 hf12 he01 he12 (1+3*ε*(1+ε)^2) (by positivity) (by
      intro u
      rw [hB,Matrix.transpose_mul,← Matrix.mulVec_mulVec]
      convert (originalGauss_upper_linear_near_identity (originalUpperAffineInv g)
        (ε*(1+ε)^2) (by positivity) hgi _).2 using 1
      ring)
  refine ⟨?_,?_,?_⟩
  · apply (gaussPhysicalNorm_add _ _).trans
    apply add_le_add_left
    rw [mul_comm (3*ε)]
    exact (physicalEuclideanNorm_mulVec_le_fullHS _ _).trans
      (mul_le_mul_of_nonneg_left (originalUpper_center_euclidean_bound g ε hε hg)
        (matrixFullHSNorm_nonneg _))
  · rw [hC,Matrix.det_mul]
    simp [originalUpperLinearMatrix,Matrix.det_fin_three]
  · intro i
    exact ⟨(div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hl i),hu i⟩

theorem originalGauss_small_coefficient_factor (k : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (F : CoefficientSpace k) (g : Fin 6 → ℝ), ‖g‖ ≤ 1 →
      coefficientEuclideanNorm (originalUpperCoefficientPullback F g) ≤
        (1+A*‖g‖)*coefficientEuclideanNorm F := by
  obtain ⟨A,hA,hVar⟩ := originalGauss_complete_pullback_variation k
  refine ⟨A,hA,?_⟩
  intro F g hg
  let n := coefficientEuclideanNorm F
  have hn : 0 ≤ n := coefficientEuclideanNorm_nonneg F
  have hNorm (s : ℝ) (a : CoefficientSpace k) :
      coefficientEuclideanNorm (s • a) = |s| * coefficientEuclideanNorm a := by
    simp only [coefficientEuclideanNorm_eq_norm,map_smul,norm_smul,Real.norm_eq_abs]
  have hscale (s : ℝ) (a : CoefficientSpace k) :
      originalUpperCoefficientPullback (s • a) g = s • originalUpperCoefficientPullback a g :=
    (affineCoefficientMap k ![g 2,g 4,g 5] (originalUpperLinearMatrix g)).map_smul s a
  by_cases h : n = 0
  · have hf : F = 0 := by
      rw [show n = coefficientEuclideanNorm F from rfl,coefficientEuclideanNorm_eq_norm,norm_eq_zero] at h
      exact (WithLp.linearEquiv 2 ℝ (CoefficientSpace k)).symm.injective (by simpa using h)
    subst F
    have hzero : originalUpperCoefficientPullback (0 : CoefficientSpace k) g = 0 :=
      (affineCoefficientMap k ![g 2,g 4,g 5] (originalUpperLinearMatrix g)).map_zero
    rw [hzero]
    simp [coefficientEuclideanNorm]
  have hn0 : 0 < n := lt_of_le_of_ne hn (Ne.symm h)
  let V := n⁻¹ • F
  have hV : coefficientEuclideanNorm V = 1 := by
    dsimp only [V]
    rw [hNorm,abs_of_pos (inv_pos.mpr hn0)]
    exact inv_mul_cancel₀ h
  have hVg := hVar V 1 le_rfl hV.le g 0 hg (by simp)
  rw [originalUpperCoefficientPullback_identity',sub_zero,mul_one] at hVg
  have hW := coefficientEuclideanNorm_sub_le (originalUpperCoefficientPullback V g) V
  rw [hV] at hW
  have hnormV : coefficientEuclideanNorm (originalUpperCoefficientPullback V g) ≤ 1+A*‖g‖ := by linarith
  have hF : F = n • V := by simp [V,smul_smul,h]
  calc
    coefficientEuclideanNorm (originalUpperCoefficientPullback F g) =
        n * coefficientEuclideanNorm (originalUpperCoefficientPullback V g) := by
      conv_lhs => congr; congr; rw [hF]
      rw [hscale,hNorm,abs_of_nonneg hn]
    _ ≤ _ := by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hnormV hn

theorem originalGauss_small_augmented_stop (k : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (F : CoefficientSpace k) (M : Matrix (Fin 3) (Fin 3) ℝ)
      (g : Fin 6 → ℝ) (ε a : ℝ), 0 ≤ ε → ε ≤ 1/4 → ‖g‖ ≤ ε →
      (∀ u : PhysicalSpace, a^2 * physicalEuclideanNorm u^2 ≤
        coefficientEuclideanNorm (directionalCoefficientMap k u F)^2 +
          physicalEuclideanNorm (M *ᵥ u)^2) →
      let ε' := ε*(1+ε)^2
      let D := (1+A*ε')*(1+3*ε')
      ∀ u : PhysicalSpace,
        (a/D)^2 * physicalEuclideanNorm u^2 ≤
          coefficientEuclideanNorm (directionalCoefficientMap k u (originalUpperCoefficientPullback F g))^2 +
            physicalEuclideanNorm ((M * originalUpperLinearMatrix g) *ᵥ u)^2 := by
  obtain ⟨A,hA,hcoeff⟩ := originalGauss_small_coefficient_factor k
  refine ⟨A,hA,?_⟩
  intro F M g ε a hε he hg hstop ε' D u
  let v := originalUpperLinearMatrix g *ᵥ u
  let G := directionalCoefficientMap k u (originalUpperCoefficientPullback F g)
  have hε' : 0 ≤ ε' := by dsimp [ε']; positivity
  have hε'₁ : ε' ≤ 1 := by
    have h₀ : ε*(1+ε)^2 ≤ (1/4 : ℝ)*(1+1/4)^2 := by gcongr
    dsimp [ε']
    linarith
  have hgi : ‖originalUpperAffineInv g‖ ≤ ε' := originalUpperAffineInv_norm_bound g ε hε hg
  have hU : physicalEuclideanNorm u ≤ (1+3*ε')*physicalEuclideanNorm v := by
    have hu : originalUpperLinearMatrix (originalUpperAffineInv g) *ᵥ v = u := by
      dsimp [v]
      rw [Matrix.mulVec_mulVec,(originalUpperLinearMatrix_inverse' g).1,Matrix.one_mulVec]
    rw [← hu]
    exact (originalGauss_upper_linear_near_identity (originalUpperAffineInv g) ε' hε' hgi v).1
  have hdir : originalUpperCoefficientPullback G (originalUpperAffineInv g) =
      directionalCoefficientMap k v F := by
    dsimp [G,v]
    rw [originalUpper_directional_covariance,originalUpperCoefficientPullback_comp,
      (originalUpperAffineComp_inv g).2,originalUpperCoefficientPullback_identity']
  let L := 1+A*ε'
  let Q := 1+3*ε'
  have hA0 : 0 ≤ A := by linarith
  have hL : 1 ≤ L := by dsimp [L]; linarith [mul_nonneg hA0 hε']
  have hQ : 1 ≤ Q := by dsimp [Q]; linarith
  have hD : D = L * Q := rfl
  have hG : coefficientEuclideanNorm (directionalCoefficientMap k v F) ≤ L*coefficientEuclideanNorm G := by
    rw [← hdir]
    exact (hcoeff G _ (hgi.trans hε'₁)).trans
      (mul_le_mul_of_nonneg_right (by dsimp [L]; gcongr) (coefficientEuclideanNorm_nonneg _))
  have hsq := (sq_le_sq₀ (coefficientEuclideanNorm_nonneg _)
    (mul_nonneg (by linarith : 0 ≤ L) (coefficientEuclideanNorm_nonneg _))).mpr hG
  have hqu := (sq_le_sq₀ (physicalEuclideanNorm_nonneg _)
    (mul_nonneg (by linarith : 0 ≤ Q) (physicalEuclideanNorm_nonneg _))).mpr hU
  have he₁ : (a/D)^2 * physicalEuclideanNorm u^2 * L^2 ≤
      a^2 * physicalEuclideanNorm v^2 := by
    rw [hD]
    have hL0 : L ≠ 0 := by linarith
    have hQ0 : Q ≠ 0 := by linarith
    calc
      _ = (a/Q)^2*physicalEuclideanNorm u^2 := by field_simp; ring
      _ ≤ (a/Q)^2*(Q*physicalEuclideanNorm v)^2 := mul_le_mul_of_nonneg_left hqu (sq_nonneg _)
      _ = _ := by field_simp; ring
  have he₂ :
      coefficientEuclideanNorm (directionalCoefficientMap k v F)^2 +
        physicalEuclideanNorm (M *ᵥ v)^2 ≤
        (coefficientEuclideanNorm G^2 + physicalEuclideanNorm (M *ᵥ v)^2) * L^2 := by
    have hL2 : 1 ≤ L^2 := one_le_pow₀ hL
    nlinarith only [hsq,mul_le_mul_of_nonneg_right hL2 (sq_nonneg (physicalEuclideanNorm (M *ᵥ v)))]
  rw [← Matrix.mulVec_mulVec]
  exact le_of_mul_le_mul_right (he₁.trans ((hstop v).trans he₂)) (by positivity : 0 < L^2)

end PaperI
