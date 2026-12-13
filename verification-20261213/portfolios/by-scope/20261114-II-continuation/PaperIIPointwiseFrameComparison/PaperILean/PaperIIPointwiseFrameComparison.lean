import PaperILean.AffineVectorFieldCoefficient
import PaperILean.TensorContractionBounds
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Paper II II439–II445. Exchange between the same physical variation
in two distinct singular frames. -/

noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
open Matrix PaperI

namespace PaperII.PointwiseFrameComparison

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

def matrixHS (W : Mat) : ℝ := coordinateL2Norm (fun ij : Fin 3 × Fin 3 => W ij.1 ij.2)

theorem matrixHS_sq (W : Mat) :
    matrixHS W ^ 2 = ∑ i, ∑ j, (W i j)^2 := by
  rw [matrixHS, coordinateL2Norm_sq, Fintype.sum_prod_type]

theorem matrixHS_nonneg (W : Mat) : 0 ≤ matrixHS W :=
  coordinateL2Norm_nonneg _

def normalizedLinear (r u : PhysicalSpace) : Mat :=
  !![0,u 0,u 1; -(r 0)^2*u 0,0,u 2; -(r 1)^2*u 1,-(r 2)^2*u 2,0]

theorem normalizedLinear_HS (r u : PhysicalSpace)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) :
    physicalEuclideanNorm u ≤ matrixHS (normalizedLinear r u) ∧
    matrixHS (normalizedLinear r u) ≤ Real.sqrt 2 * physicalEuclideanNorm u := by
  have H0 := matrixHS_nonneg (normalizedLinear r u)
  have hu := physicalEuclideanNorm_nonneg u
  have hr0 := pow_le_one₀ (hr 0).1 (hr 0).2 (n := 4)
  have hr1 := pow_le_one₀ (hr 1).1 (hr 1).2 (n := 4)
  have hr2 := pow_le_one₀ (hr 2).1 (hr 2).2 (n := 4)
  constructor
  · apply (sq_le_sq₀ hu H0).mp
    rw [matrixHS_sq, physicalEuclideanNorm, coordinateL2Norm_sq]
    simp [Fin.sum_univ_three, normalizedLinear]
    nlinarith [sq_nonneg (r 0 ^ 2 * u 0), sq_nonneg (r 1 ^ 2 * u 1),
      sq_nonneg (r 2 ^ 2 * u 2)]
  · apply (sq_le_sq₀ H0 (mul_nonneg (Real.sqrt_nonneg _) hu)).mp
    rw [matrixHS_sq, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
      physicalEuclideanNorm, coordinateL2Norm_sq]
    simp [Fin.sum_univ_three, normalizedLinear]
    nlinarith [mul_le_mul_of_nonneg_right hr0 (sq_nonneg (u 0)),
      mul_le_mul_of_nonneg_right hr1 (sq_nonneg (u 1)),
      mul_le_mul_of_nonneg_right hr2 (sq_nonneg (u 2))]

def normalizedTranslation (B : Mat) (v : PhysicalSpace) : PhysicalSpace := B⁻¹ *ᵥ v
def normalizedSkew (B W : Mat) : Mat := B⁻¹ * W * B

/-- Both variations describe one and the same physical center velocity and
physical skew matrix. -/
theorem physical_variation_exchange (B Bh : Mat) (hB : IsUnit B.det)
    (v : PhysicalSpace) (W : Mat) :
    let G := B⁻¹ * Bh
    B * G = Bh ∧
    normalizedTranslation Bh v = G⁻¹ *ᵥ normalizedTranslation B v ∧
    normalizedSkew Bh W = G⁻¹ * normalizedSkew B W * G := by
  dsimp
  have h := Matrix.mul_nonsing_inv_cancel_left B Bh hB
  have hi : (B⁻¹ * Bh)⁻¹ = Bh⁻¹ * B := by
    rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hB]
  refine ⟨h, ?_, ?_⟩
  · rw [normalizedTranslation, normalizedTranslation, hi,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv_cancel_right _ _ hB]
  · rw [normalizedSkew, normalizedSkew, hi]
    calc
      Bh⁻¹ * W * Bh = Bh⁻¹ * W * (B * (B⁻¹ * Bh)) := by rw [h]
      _ = Bh⁻¹ * B * (B⁻¹ * W * B) * (B⁻¹ * Bh) := by
        simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hB]

/-- The relative substitution in the actual nonconstant coefficient space. -/
theorem same_center_coefficients (B G : Mat) (c : PhysicalSpace)
    (F : CoefficientSpace 3) :
    affineCoefficientMap 3 c (B * G) F =
      affineCoefficientMap 3 0 G (affineCoefficientMap 3 c B F) := by
  simpa only [Matrix.mulVec_zero, add_zero] using
    (affineCoefficientMap_comp 3 c 0 B G F).symm

theorem degreewise_pullback (G : Mat) (F : CoefficientSpace 3) (n : ℕ) :
    iteratedFDeriv ℝ (n+1) (phase (affineCoefficientMap 3 0 G F)) 0 =
      (iteratedFDeriv ℝ (n+1) (phase F) 0).compContinuousLinearMap
        (fun _ => frameLinearMap G) := by
  rw [iteratedFDeriv_phase_affine_positive]
  change (iteratedFDeriv ℝ (n+1) (phase F) (0 + G *ᵥ 0)).compContinuousLinearMap
    (fun _ => frameLinearMap G) = _
  simp

/-- The actual affine field action is covariant on the complete
nonconstant coefficient representation. -/
theorem affine_field_covariant (G : Mat) (h hh : PhysicalSpace) (M Mh : Mat)
    (ht : G *ᵥ hh = h) (hM : G * Mh = M * G) (F : CoefficientSpace 3) :
    affineFieldCoefficientMap 3 hh Mh (affineCoefficientMap 3 0 G F) =
      affineCoefficientMap 3 0 G (affineFieldCoefficientMap 3 h M F) := by
  apply coefficient_ext
  intro x
  rw [phase_affineFieldCoefficientMap, phase_affineCoefficientMap,
    phase_affineFieldCoefficientMap, phase_affineFieldCoefficientMap]
  have happ (u w : PhysicalSpace) :
      fderiv ℝ (phase (affineCoefficientMap 3 0 G F)) u w =
        fderiv ℝ (phase F) (G *ᵥ u) (G *ᵥ w) := by
    have hh : (phase (affineCoefficientMap 3 0 G F)) =
        fun x => (phase F) (frameLinearMap G x) := by
      funext x
      rw [phase_affineCoefficientMap, phase_zero, sub_zero, affinePoint_eq_frame,
        zero_add]
    rw [hh]
    have HD := ((contDiff_phase F 1).differentiable (by norm_num) _).hasFDerivAt.comp u
      (frameLinearMap G).hasFDerivAt
    change (fderiv ℝ (phase F ∘ frameLinearMap G) u) w = _
    rw [HD.fderiv, ContinuousLinearMap.comp_apply, frameLinearMap_apply, frameLinearMap_apply]
  rw [happ, happ, Matrix.mulVec_add, Matrix.mulVec_mulVec, hM, ← Matrix.mulVec_mulVec, ht]
  simp only [affinePoint_eq_frame, zero_add, frameLinearMap_apply, mulVec_zero,
    add_zero, sub_self, sub_zero]

theorem matrixHS_mul_le (A B : Mat) : matrixHS (A*B) ≤ matrixHS A * matrixHS B := by
  apply (sq_le_sq₀ (matrixHS_nonneg _) (mul_nonneg (matrixHS_nonneg _) (matrixHS_nonneg _))).mp
  simp only [matrixHS_sq, Matrix.mul_apply, mul_pow]
  calc
    (∑ i, ∑ j, (∑ k, A i k * B k j)^2) ≤
        ∑ i, ∑ j, ((∑ k, (A i k)^2) * (∑ k, (B k j)^2)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) (fun k => B k j)
    _ = (∑ i, ∑ j, (A i j)^2) * (∑ i, ∑ j, (B i j)^2) := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, Finset.sum_comm (f := fun i j : Fin 3 => B j i ^ 2)]

theorem coordL2_mulVec_le (A : Mat) (v : PhysicalSpace) :
    physicalEuclideanNorm (A *ᵥ v) ≤ ‖A‖ * physicalEuclideanNorm v := by
  simp only [physicalEuclideanNorm, coordinateL2Norm_eq_norm]
  rw [Matrix.cstar_norm_def]
  have h := (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) A).le_opNorm
    ((WithLp.equiv 2 (Fin 3 → ℝ)).symm v)
  simpa [Matrix.toLin'_apply] using h

theorem abs_entry_le_matrix_norm (A : Mat) (i j : Fin 3) : |A i j| ≤ ‖A‖ := by
  have hb : physicalEuclideanNorm (Pi.single j (1 : ℝ)) = 1 := by
    unfold physicalEuclideanNorm
    rw [coordinateL2Norm_eq_norm]
    change ‖EuclideanSpace.single j (1 : ℝ)‖ = _
    simp
  have hc := coordL2_mulVec_le A (Pi.single j (1 : ℝ))
  rw [hb, mul_one] at hc
  have hv : A *ᵥ Pi.single j (1 : ℝ) = fun i => A i j := by
    ext i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hv] at hc
  have hd := PiLp.norm_apply_le ((WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => A i j)) i
  rw [physicalEuclideanNorm, coordinateL2Norm_eq_norm] at hc
  simpa [Real.norm_eq_abs] using hd.trans hc

theorem matrixHS_le (A : Mat) : matrixHS A ≤ 3*‖A‖ := by
  apply (sq_le_sq₀ (matrixHS_nonneg _) (by positivity)).mp
  rw [matrixHS_sq]
  have h : ∀ i j, (A i j)^2 ≤ ‖A‖^2 := by
    intro i j
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_entry_le_matrix_norm A i j) 2
  exact (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j).trans_eq
    (by simp [Fin.sum_univ_three]; ring)

theorem euclidean_le_pi (v : PhysicalSpace) : physicalEuclideanNorm v ≤ 3 * ‖v‖ := by
  have h : ∀ i : Fin 3, (v i)^2 ≤ ‖v‖^2 := by
    intro i
    simpa [Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg (v i)) (norm_le_pi_norm v i) 2
  have hsq : physicalEuclideanNorm v ^ 2 ≤ 3 * ‖v‖^2 := by
    unfold physicalEuclideanNorm
    rw [coordinateL2Norm_sq]
    exact (Finset.sum_le_sum fun i _ => h i).trans_eq (by simp [Fin.sum_univ_three])
  have hq : physicalEuclideanNorm v^2 ≤ (3 * ‖v‖)^2 := by
    nlinarith [sq_nonneg ‖v‖]
  exact (sq_le_sq₀ (physicalEuclideanNorm_nonneg _) (by positivity)).mp hq

theorem pi_le_euclidean (v : PhysicalSpace) : ‖v‖ ≤ physicalEuclideanNorm v := by
  apply (pi_norm_le_iff_of_nonneg (physicalEuclideanNorm_nonneg v)).2
  intro i
  simpa [physicalEuclideanNorm, coordinateL2Norm_eq_norm] using
    PiLp.norm_apply_le ((WithLp.equiv 2 (Fin 3 → ℝ)).symm v) i

theorem frameLinearMap_bound (G : Mat) : ‖frameLinearMap G‖ ≤ 3*‖G‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [frameLinearMap_apply]
  calc
    ‖G *ᵥ v‖ ≤ physicalEuclideanNorm (G *ᵥ v) := pi_le_euclidean _
    _ ≤ ‖G‖ * physicalEuclideanNorm v := coordL2_mulVec_le _ _
    _ ≤ (3*‖G‖)*‖v‖ := by
      rw [mul_comm (3 : ℝ) ‖G‖, mul_assoc]
      exact mul_le_mul_of_nonneg_left (euclidean_le_pi v) (norm_nonneg _)

private theorem standard_unit_norm (j : Fin 3) :
    ‖(Pi.single j (1:ℝ) : PhysicalSpace)‖ = 1 := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).2
    intro i
    by_cases h : i=j <;> simp [Pi.single_apply,h]
  · simpa using norm_le_pi_norm (Pi.single j (1:ℝ) : PhysicalSpace) j

theorem tensorHS_of_operator_le {n : ℕ} (T : TensorSpace n) :
    tensorHSNorm T ≤ 3^n*‖T‖ := by
  have h : ∀ a : Fin n → Fin 3, |tensorCoordinates T a| ≤ ‖T‖ := by
    intro a
    have he := T.le_opNorm (fun j => Pi.single (a j) (1:ℝ))
    simpa [tensorCoordinates, Real.norm_eq_abs, standard_unit_norm] using he
  have hsq : tensorHSNorm T ^ 2 ≤ (3^n : ℝ)*‖T‖^2 := by
    rw [tensorHSNorm_sq]
    have h' : ∀ a : Fin n → Fin 3, tensorCoordinates T a ^ 2 ≤ ‖T‖^2 := by
      intro a
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h a) 2
    exact (Finset.sum_le_sum fun a _ => h' a).trans_eq (by simp)
  have hp : (3^n : ℝ) ≤ (3^n)^2 := by
    have h' : (1 : ℝ) ≤ 3^n := one_le_pow₀ (by norm_num)
    nlinarith
  apply (sq_le_sq₀ (tensorHSNorm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  exact hsq.trans (mul_le_mul_of_nonneg_right hp (sq_nonneg _))

theorem operator_of_tensorHS_le {n : ℕ} (T : TensorSpace n) :
    ‖T‖ ≤ 3^n*tensorHSNorm T := by
  apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg
    (pow_nonneg (by norm_num : (0:ℝ) ≤ 3) _) (tensorHSNorm_nonneg T))
  intro v
  have hv (j : Fin n) : v j =
      ∑ x : Fin 3, v j x • (Pi.single x (1:ℝ) : PhysicalSpace) := by
    ext i
    simp [Pi.single_apply]
  have ht : T v = ∑ a : Fin n → Fin 3, (∏ j, v j (a j)) * tensorCoordinates T a := by
    have hv' : v = fun j => ∑ x : Fin 3, v j x • (Pi.single x (1:ℝ) : PhysicalSpace) :=
      funext hv
    conv_lhs => rw [hv']
    rw [ContinuousMultilinearMap.map_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp [tensorCoordinates, ContinuousMultilinearMap.map_smul_univ]
  rw [ht]
  apply (norm_sum_le _ _).trans
  calc
    (∑ a : Fin n → Fin 3, ‖(∏ j, v j (a j)) * tensorCoordinates T a‖) ≤
        ∑ _ : Fin n → Fin 3, (∏ j, ‖v j‖)*tensorHSNorm T := by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_mul, norm_prod]
      apply mul_le_mul
      · exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => norm_le_pi_norm _ _
      · rw [tensorHSNorm, coordinateL2Norm_eq_norm]
        simpa using PiLp.norm_apply_le
          ((WithLp.equiv 2 ((Fin n → Fin 3) → ℝ)).symm (tensorCoordinates T)) a
      · exact norm_nonneg _
      · exact Finset.prod_nonneg (fun _ _ => norm_nonneg _)
    _ = 3^n*tensorHSNorm T * ∏ j, ‖v j‖ := by simp; ring

theorem tensor_pullback_HS_bound {n : ℕ} (T : TensorSpace n) (G : Mat) :
    tensorHSNorm (T.compContinuousLinearMap (fun _ => frameLinearMap G)) ≤
      ((27 : ℝ)*‖G‖)^n * tensorHSNorm T := by
  calc
    _ ≤ 3^n * ‖T.compContinuousLinearMap (fun _ => frameLinearMap G)‖ :=
      tensorHS_of_operator_le _
    _ ≤ 3^n * (‖T‖ * ‖frameLinearMap G‖^n) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa using T.norm_compContinuousLinearMap_le (fun _ => frameLinearMap G)
    _ ≤ 3^n * ((3^n*tensorHSNorm T) * (3*‖G‖)^n) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul (operator_of_tensorHS_le _) (pow_le_pow_left₀ (norm_nonneg _)
        (frameLinearMap_bound _) _) (pow_nonneg (norm_nonneg _) _)
        (mul_nonneg (by positivity) (tensorHSNorm_nonneg T))
    _ = _ := by
      have hp : ((27:ℝ)*‖G‖)^n = (3:ℝ)^n * 3^n * (3*‖G‖)^n := by
        rw [← mul_pow, ← mul_pow]
        congr 1
        ring
      rw [hp]
      ac_rfl

def jetSize (n : ℕ) (F : CoefficientSpace 3) : ℝ :=
  tensorHSNorm (iteratedFDeriv ℝ (n+1) (phase F) 0)

theorem jetSize_nonneg (n : ℕ) (F : CoefficientSpace 3) : 0 ≤ jetSize n F :=
  tensorHSNorm_nonneg _

theorem jetSize_pullback (n : ℕ) (G : Mat) (F : CoefficientSpace 3) :
    jetSize n (affineCoefficientMap 3 0 G F) ≤ (27*‖G‖)^(n+1)*jetSize n F := by
  unfold jetSize
  rw [degreewise_pullback]
  exact tensor_pullback_HS_bound _ _

def fullOutputSize (F : CoefficientSpace 3) (v : PhysicalSpace) (W : Mat) : ℝ :=
  jetSize 0 F + jetSize 1 F + jetSize 2 F + physicalEuclideanNorm v + matrixHS W

def higherOutputSize (F : CoefficientSpace 3) (W : Mat) : ℝ :=
  jetSize 1 F + jetSize 2 F + matrixHS W

def normalizedInputSize (h u : PhysicalSpace) : ℝ :=
  physicalEuclideanNorm h + physicalEuclideanNorm u

private theorem all_output_pullback_bounds (A : ℝ) (hA : 1 ≤ A) (G : Mat)
    (hG : ‖G‖ ≤ A) (F : CoefficientSpace 3) (v : PhysicalSpace) (W : Mat) :
    fullOutputSize (affineCoefficientMap 3 0 G F) v W ≤ (27*A)^3*fullOutputSize F v W ∧
    higherOutputSize (affineCoefficientMap 3 0 G F) W ≤ (27*A)^3*higherOutputSize F W := by
  have hAp : (1:ℝ) ≤ 27*A := by linarith
  have hJ (n : ℕ) (hn : n+1 ≤ 3) :
      jetSize n (affineCoefficientMap 3 0 G F) ≤ (27*A)^3*jetSize n F := by
    apply (jetSize_pullback n G F).trans
    apply mul_le_mul_of_nonneg_right _ (jetSize_nonneg n F)
    exact (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hG (by norm_num)) _).trans (pow_le_pow_right₀ hAp hn)
  have hV := mul_le_mul_of_nonneg_right (one_le_pow₀ hAp (n := 3))
    (physicalEuclideanNorm_nonneg v)
  have hW := mul_le_mul_of_nonneg_right (one_le_pow₀ hAp (n := 3))
    (matrixHS_nonneg W)
  have h0 := hJ 0 (by decide)
  have h1 := hJ 1 (by decide)
  have h2 := hJ 2 (by decide)
  simp only [one_mul] at hV hW
  constructor <;> simp only [fullOutputSize, higherOutputSize] <;> linarith

private theorem reverse_inputs (A : ℝ) (hA : 1 ≤ A) (G Gi : Mat)
    (hG : ‖G‖ ≤ A) (hGi : ‖Gi‖ ≤ A)
    (h hh u uh r rh : PhysicalSpace)
    (ht : G *ᵥ hh = h)
    (hM : normalizedLinear r u = G * normalizedLinear rh uh * Gi)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (hrh : ∀ i, 0 ≤ rh i ∧ rh i ≤ 1) :
    normalizedInputSize h u ≤ (18*A^2)*normalizedInputSize hh uh := by
  have hn := (normalizedLinear_HS r u hr).1
  have hnh := (normalizedLinear_HS rh uh hrh).2
  have hTh : physicalEuclideanNorm h ≤ A * physicalEuclideanNorm hh := by
    rw [← ht]
    exact (coordL2_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right hG
      (physicalEuclideanNorm_nonneg _))
  have hRh : physicalEuclideanNorm u ≤ (18*A^2)*physicalEuclideanNorm uh := by
    apply hn.trans
    rw [hM]
    have h3G := (matrixHS_le G).trans (mul_le_mul_of_nonneg_left hG (by norm_num))
    have h3Gi := (matrixHS_le Gi).trans (mul_le_mul_of_nonneg_left hGi (by norm_num))
    have hsqrt : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_iff]
      norm_num
    have hnh₂ := hnh.trans (mul_le_mul_of_nonneg_right hsqrt
      (physicalEuclideanNorm_nonneg _))
    calc
      _ ≤ matrixHS (G * normalizedLinear rh uh) * matrixHS Gi := matrixHS_mul_le _ _
      _ ≤ (matrixHS G * matrixHS (normalizedLinear rh uh)) * matrixHS Gi :=
        mul_le_mul_of_nonneg_right (matrixHS_mul_le _ _) (matrixHS_nonneg _)
      _ ≤ ((3*A)*(2*physicalEuclideanNorm uh))*(3*A) := by
        exact mul_le_mul (mul_le_mul h3G hnh₂ (matrixHS_nonneg _) (by positivity))
          h3Gi (matrixHS_nonneg _) (mul_nonneg (by positivity)
            (mul_nonneg (by positivity) (physicalEuclideanNorm_nonneg _)))
      _ = _ := by ring
  have hTh' := hTh.trans (mul_le_mul_of_nonneg_right (show A ≤ 18*A^2 by nlinarith)
    (physicalEuclideanNorm_nonneg hh))
  unfold normalizedInputSize
  linarith

/-- Quantitative comparison for the actual full and degree-two/degree-three
augmented outputs from the same skew/translation direction. The six entries
of the normalized rotation maps are the ordinary ordered singular entries. -/
theorem pointwise_reference_transfer_given_coordinates
    (A σ : ℝ) (hA : 1 ≤ A) (hσ : 0 ≤ σ)
    (G Gi : Mat) (hG : ‖G‖ ≤ A) (hGi : ‖Gi‖ ≤ A)
    (F : CoefficientSpace 3) (v : PhysicalSpace) (W : Mat)
    (h hh u uh r rh : PhysicalSpace)
    (ht : G *ᵥ hh = h)
    (hM : normalizedLinear r u = G * normalizedLinear rh uh * Gi)
    (hMh : G * normalizedLinear rh uh = normalizedLinear r u * G)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (hrh : ∀ i, 0 ≤ rh i ∧ rh i ≤ 1) :
    let T := affineFieldCoefficientMap 3 h (normalizedLinear r u) F
    let Th := affineFieldCoefficientMap 3 hh (normalizedLinear rh uh)
      (affineCoefficientMap 3 0 G F)
    let c := 1 / ((18*A^2) * (27*A)^3)
    (σ*normalizedInputSize hh uh ≤ fullOutputSize Th v W →
      c*σ*normalizedInputSize h u ≤ fullOutputSize T v W) ∧
    (σ*normalizedInputSize hh uh ≤ higherOutputSize Th W →
      c*σ*normalizedInputSize h u ≤ higherOutputSize T W) := by
  dsimp only
  rw [affine_field_covariant G h hh _ _ ht hMh]
  have hi := reverse_inputs A hA G Gi hG hGi h hh u uh r rh ht hM hr hrh
  obtain ⟨hfull, hhigh⟩ := all_output_pullback_bounds A hA G hG
    (affineFieldCoefficientMap 3 h (normalizedLinear r u) F) v W
  have hA0 : 0 < A := by linarith
  have hK : 0 < (18*A^2)*(27*A)^3 := by positivity
  have close {Y Yh : ℝ}
      (hY : Yh ≤ (27*A)^3*Y)
      (hYh : σ*normalizedInputSize hh uh ≤ Yh) :
      1/((18*A^2)*(27*A)^3)*σ*normalizedInputSize h u ≤ Y := by
    have hc := mul_le_mul_of_nonneg_left hi hσ
    have hct := mul_le_mul_of_nonneg_left (hYh.trans hY)
      (show 0 ≤ 18*A^2 by positivity)
    rw [show (1/((18*A^2)*(27*A)^3)*σ*normalizedInputSize h u) =
      (σ*normalizedInputSize h u)/((18*A^2)*(27*A)^3) by ring]
    apply (div_le_iff₀ hK).2
    exact hc.trans (by convert hct using 1 <;> ring)
  exact ⟨close hfull, close hhigh⟩

end PaperII.PointwiseFrameComparison
