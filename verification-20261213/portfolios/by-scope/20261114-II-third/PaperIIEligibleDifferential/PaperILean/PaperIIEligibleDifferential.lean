import PaperILean.PaperIICubicThresholds
import PaperILean.PaperIIFrameComparisonWhole
import PaperILean.PaperIIRegularizer
import PaperILean.TensorOrthogonalInvariance
import Mathlib.Tactic

/-! Paper II II457–465. The derivative blocks in the threshold and
frame-comparison formulations use the same raw ordered tensor norms. -/
noncomputable section

open scoped Matrix Matrix.L2OpNorm BigOperators
open Matrix PaperI
namespace PaperII.EligibleDifferential

open PaperII.CubicThresholds PaperII.FrameComparisonWhole PaperII.RankTwo
open PaperII.SmallCubic PaperII.PointwiseFrameComparison PaperII.Regularizer

private abbrev MPoly := MvPolynomial (Fin 3) ℝ
private abbrev M := Matrix (Fin 3) (Fin 3) ℝ

/-- Literal normalized linear covector, identified with its Euclidean vector. -/
def normalizedLinearJet (F : CoefficientSpace 3) (c : Vec) (B : M) : Vec :=
  tensorCoordinates (affineJetTensor F c B 1) ∘ fun i => ![i]

private theorem rawTensor_of_normalized_coeff (F : CoefficientSpace 3) (c : Vec) (B : M)
    (n : ℕ) :
    iteratedFDeriv ℝ (n+1) (phase (affineCoefficientMap 3 c B F)) 0 =
      affineJetTensor F c B (n+1) := by
  apply ContinuousMultilinearMap.ext
  intro v
  rw [affineJetTensor_apply]
  exact iteratedFDeriv_phase_affine_zero_positive 3 c B F n v

private theorem cubic_first_partial₄ (P : MPoly) (hP : P.totalDegree ≤ 3)
    (i j k l : Fin 3) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j
      (MvPolynomial.pderiv k (MvPolynomial.pderiv l P))) = 0 := by
  have hc : (MvPolynomial.pderiv j (MvPolynomial.pderiv k (MvPolynomial.pderiv l P))).totalDegree = 0 := by
    apply Nat.eq_zero_of_le_zero
    have hl := totalDegree_polynomialPartial_le l P
    have hk := totalDegree_polynomialPartial_le k (MvPolynomial.pderiv l P)
    have hj := totalDegree_polynomialPartial_le j (MvPolynomial.pderiv k (MvPolynomial.pderiv l P))
    omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hc, MvPolynomial.pderiv_C]

private theorem firstPartial_field (P : MPoly) (h : Vec) (N : M) (i : Fin 3) :
    (MvPolynomial.pderiv i) (affineFieldPolynomialMap h N P) =
      ∑ l : Fin 3, (MvPolynomial.C (N l i) * MvPolynomial.pderiv l P +
        affineCoordinate h N l * MvPolynomial.pderiv i (MvPolynomial.pderiv l P)) := by
  simp only [affineFieldPolynomialMap_apply, map_sum, MvPolynomial.pderiv_mul,
    pderiv_affineCoordinate, smul_eq_mul]

private theorem secondPartial_field (P : MPoly) (h : Vec) (N : M) (i j : Fin 3) :
    (MvPolynomial.pderiv i) (MvPolynomial.pderiv j (affineFieldPolynomialMap h N P)) =
      ∑ l : Fin 3, (MvPolynomial.C (N l j) * MvPolynomial.pderiv i (MvPolynomial.pderiv l P) +
        MvPolynomial.C (N l i) * MvPolynomial.pderiv j (MvPolynomial.pderiv l P) +
        affineCoordinate h N l *
          MvPolynomial.pderiv i (MvPolynomial.pderiv j (MvPolynomial.pderiv l P))) := by
  rw [firstPartial_field]
  simp only [map_sum, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, mul_zero,
    zero_add, add_zero, pderiv_affineCoordinate]
  apply Finset.sum_congr rfl
  intro l _
  ring

private theorem thirdPartial_field (P : MPoly) (hP : P.totalDegree ≤ 3)
    (h : Vec) (N : M) (i j k : Fin 3) :
    (MvPolynomial.pderiv i)
      (MvPolynomial.pderiv j (MvPolynomial.pderiv k (affineFieldPolynomialMap h N P))) =
      ∑ l : Fin 3, (
        MvPolynomial.C (N l i) * MvPolynomial.pderiv j (MvPolynomial.pderiv k (MvPolynomial.pderiv l P)) +
        MvPolynomial.C (N l j) * MvPolynomial.pderiv i (MvPolynomial.pderiv k (MvPolynomial.pderiv l P)) +
        MvPolynomial.C (N l k) * MvPolynomial.pderiv i (MvPolynomial.pderiv j (MvPolynomial.pderiv l P))) := by
  rw [secondPartial_field]
  simp only [map_sum, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, mul_zero,
    zero_add, add_zero, pderiv_affineCoordinate, cubic_first_partial₄ P hP]
  apply Finset.sum_congr rfl
  intro l _
  ring

private theorem jetPartial_eval (F : CoefficientSpace 3) (c : Vec) (B : M)
    (n : ℕ) (w : Fin (n+1) → Fin 3) :
    let P := coefficientPolynomial (affineCoefficientMap 3 c B F)
    MvPolynomial.eval (0 : Vec) (iteratedPolynomialPartial (n+1) w P) =
      tensorCoordinates (affineJetTensor F c B (n+1)) w := by
  dsimp only
  rw [← iteratedFDeriv_phase_coordinate, ← rawTensor_of_normalized_coeff]
  rfl

private theorem linear_partial (F : CoefficientSpace 3) (c : Vec) (B : M) (i : Fin 3) :
    MvPolynomial.eval (0 : Vec) (MvPolynomial.pderiv i
      (coefficientPolynomial (affineCoefficientMap 3 c B F))) =
      normalizedLinearJet F c B i :=
  jetPartial_eval F c B 0 ![i]

private theorem quadratic_partial (F : CoefficientSpace 3) (c : Vec) (B : M) (i j : Fin 3) :
    MvPolynomial.eval (0 : Vec) (MvPolynomial.pderiv i (MvPolynomial.pderiv j
      (coefficientPolynomial (affineCoefficientMap 3 c B F)))) =
      quadraticEntry (normalizedQuadratic F c B) i j :=
  jetPartial_eval F c B 1 ![i,j]

private theorem cubic_partial (F : CoefficientSpace 3) (c : Vec) (B : M) (i j k : Fin 3) :
    MvPolynomial.eval (0 : Vec) (MvPolynomial.pderiv i (MvPolynomial.pderiv j (MvPolynomial.pderiv k
      (coefficientPolynomial (affineCoefficientMap 3 c B F))))) =
      cubicEntry (normalizedCubic F c B) i j k :=
  jetPartial_eval F c B 2 ![i,j,k]

private theorem q_sym (Q : SymmetricTensor 2) (i j : Fin 3) :
    quadraticEntry Q i j = quadraticEntry Q j i := by
  have h := symmetricTensor_perm Q (coordinateVector ∘ ![i,j]) (Equiv.swap 0 1)
  change Q.val (coordinateVector ∘ ![i,j]) = Q.val (coordinateVector ∘ ![j,i])
  rw [← h]
  congr 1
  funext k
  fin_cases k <;> simp [Equiv.swap_apply_def, Function.comp_def]

private theorem c_cycle (C : SymmetricTensor 3) (i j k : Fin 3) :
    cubicEntry C i j k = cubicEntry C k i j := by
  let σ := (Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)
  have h := symmetricTensor_perm C (coordinateVector ∘ ![i,j,k]) σ
  change C.val (coordinateVector ∘ ![i,j,k]) = C.val (coordinateVector ∘ ![k,i,j])
  rw [← h]
  congr 1
  funext l
  fin_cases l <;> simp [σ, Equiv.swap_apply_def, Function.comp_def]

private theorem c_swap_last (C : SymmetricTensor 3) (i j k : Fin 3) :
    cubicEntry C i j k = cubicEntry C i k j := by
  have h := symmetricTensor_perm C (coordinateVector ∘ ![i,j,k]) (Equiv.swap 1 2)
  change C.val (coordinateVector ∘ ![i,j,k]) = C.val (coordinateVector ∘ ![i,k,j])
  rw [← h]
  congr 1
  funext l
  fin_cases l <;> simp [Equiv.swap_apply_def, Function.comp_def]

private theorem fieldPartial (F : CoefficientSpace 3) (h : Vec) (N : M) (n : ℕ)
    (w : Fin (n+1) → Fin 3) :
    tensorCoordinates (iteratedFDeriv ℝ (n+1) (phase (affineFieldCoefficientMap 3 h N F)) 0) w =
      MvPolynomial.eval (0 : Vec) (iteratedPolynomialPartial (n+1) w
        (affineFieldPolynomialMap h N (coefficientPolynomial F))) := by
  rw [tensorCoordinates, iteratedFDeriv_phase_coordinate, polynomial_affineFieldCoefficientMap,
    sub_eq_add_neg, ← map_neg, iteratedPolynomialPartial_add, iteratedPolynomialPartial_C_succ,
    add_zero]

private theorem rawField_linear (F : CoefficientSpace 3) (c : Vec) (B : M)
    (h : Vec) (N : M) (i : Fin 3) :
    tensorCoordinates (iteratedFDeriv ℝ 1
      (phase (affineFieldCoefficientMap 3 h N (affineCoefficientMap 3 c B F))) 0) ![i] =
      (quadraticMatrix (normalizedQuadratic F c B) *ᵥ h +
        Nᵀ *ᵥ normalizedLinearJet F c B) i := by
  rw [fieldPartial]
  change MvPolynomial.eval (0 : Vec) (MvPolynomial.pderiv i
    (affineFieldPolynomialMap h N (coefficientPolynomial (affineCoefficientMap 3 c B F)))) = _
  rw [firstPartial_field]
  simp only [map_sum, map_add, map_mul, MvPolynomial.eval_C, linear_partial,
    quadratic_partial, eval_affineCoordinate, affinePoint_zero, Matrix.mulVec_zero, add_zero,
    Pi.add_apply, Matrix.mulVec, Matrix.transpose_apply, dotProduct, quadraticMatrix]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  ring

private theorem rawField_quadratic (F : CoefficientSpace 3) (c : Vec) (B : M)
    (h : Vec) (N : M) (i j : Fin 3) :
    tensorCoordinates (iteratedFDeriv ℝ 2
      (phase (affineFieldCoefficientMap 3 h N (affineCoefficientMap 3 c B F))) 0) ![i,j] =
      quadraticAction (normalizedQuadratic F c B) (normalizedCubic F c B) N h i j := by
  rw [fieldPartial]
  change MvPolynomial.eval (0 : Vec) (MvPolynomial.pderiv i (MvPolynomial.pderiv j
    (affineFieldPolynomialMap h N (coefficientPolynomial (affineCoefficientMap 3 c B F))))) = _
  rw [secondPartial_field]
  simp only [map_sum, map_add, map_mul, MvPolynomial.eval_C, quadratic_partial, cubic_partial,
    eval_affineCoordinate, affinePoint_zero, Matrix.mulVec_zero, add_zero,
    quadraticAction, Matrix.mul_apply, Matrix.transpose_apply, quadraticMatrix, Matrix.add_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [q_sym (normalizedQuadratic F c B) j l, c_cycle (normalizedCubic F c B) i j l]
  ring

private theorem rawField_cubic (F : CoefficientSpace 3) (c : Vec) (B : M)
    (h : Vec) (N : M) (i j k : Fin 3) :
    tensorCoordinates (iteratedFDeriv ℝ 3
      (phase (affineFieldCoefficientMap 3 h N (affineCoefficientMap 3 c B F))) 0) ![i,j,k] =
      cubicAction (normalizedCubic F c B) N i j k := by
  rw [fieldPartial]
  change MvPolynomial.eval (0 : Vec) (MvPolynomial.pderiv i (MvPolynomial.pderiv j
    (MvPolynomial.pderiv k (affineFieldPolynomialMap h N
      (coefficientPolynomial (affineCoefficientMap 3 c B F)))))) = _
  rw [thirdPartial_field _ (coefficientPolynomial_totalDegree _) h N i j k]
  simp only [map_sum, map_add, map_mul, MvPolynomial.eval_C, cubic_partial, cubicAction]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [c_cycle (normalizedCubic F c B) j k l,
    c_swap_last (normalizedCubic F c B) i k l]

private theorem ratio13 (d : Vec) (hd : 0 < d 1) :
    d 0/d 2 = (d 0/d 1)*(d 1/d 2) := by
  rw [div_eq_mul_inv (d 0) (d 1), div_eq_mul_inv (d 1) (d 2),
    ← mul_assoc, mul_assoc (d 0), inv_mul_cancel₀ hd.ne', mul_one, div_eq_mul_inv]

private theorem normalized_rotation (d u : Vec) (hd : 0 < d 1) :
    normalizedLinear (frameRatios d) u = normalLinear (d 0/d 1) (d 1/d 2) u := by
  unfold normalizedLinear frameRatios normalLinear
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_succ]
  rw [ratio13 d hd]
  rfl

private theorem physical_rotation (d u : Vec) (hd : 0 < d 1) :
    rotationOutput (frameRatios d) u = physicalSkew (d 0/d 1) (d 1/d 2) u := by
  unfold rotationOutput frameRatios physicalSkew
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_succ]
  rw [ratio13 d hd]
  simp [Matrix.vecHead, Matrix.vecTail]

private theorem sum_one_words (f : Fin 3 → ℝ) (t : (Fin 1 → Fin 3) → ℝ)
    (ht : ∀ i, t ![i] = f i) :
    ∑ w : Fin 1 → Fin 3, (t w)^2 = ∑ i : Fin 3, (f i)^2 := by
  let E : Fin 3 ≃ (Fin 1 → Fin 3) :=
    { toFun := fun i => ![i]
      invFun := fun v => v 0
      left_inv := fun _ => rfl
      right_inv := fun w => by funext j; fin_cases j; rfl }
  exact Fintype.sum_equiv E.symm _ _ (fun w => by
    have e := ht (E.symm w)
    change t (E (E.symm w)) = f (E.symm w) at e
    rw [E.apply_symm_apply] at e
    rw [e])

private theorem sum_two_words (f : Fin 3 → Fin 3 → ℝ) (t : (Fin 2 → Fin 3) → ℝ)
    (ht : ∀ i j, t ![i,j] = f i j) :
    ∑ w : Fin 2 → Fin 3, (t w)^2 = ∑ i : Fin 3, ∑ j : Fin 3, (f i j)^2 := by
  let E := finTwoArrowEquiv (Fin 3)
  rw [← Fintype.sum_prod_type (f := fun p : Fin 3 × Fin 3 => (f p.1 p.2)^2)]
  apply Fintype.sum_equiv E
  intro w
  have e := ht (w 0) (w 1)
  have hw : ![w 0,w 1] = w := by funext i; fin_cases i <;> rfl
  rw [hw] at e
  simpa [E, finTwoArrowEquiv] using congrArg (fun x : ℝ => x^2) e

private theorem sum_three_words (f : Fin 3 → Fin 3 → Fin 3 → ℝ) (t : (Fin 3 → Fin 3) → ℝ)
    (ht : ∀ i j k, t ![i,j,k] = f i j k) :
    ∑ w : Fin 3 → Fin 3, (t w)^2 =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (f i j k)^2 := by
  let E := (tensorWordHeadTailEquiv 2).trans
    (Equiv.prodCongr (Equiv.refl (Fin 3)) (finTwoArrowEquiv (Fin 3)))
  calc
    _ = ∑ p : Fin 3 × Fin 3 × Fin 3, (f p.1 p.2.1 p.2.2)^2 := by
      apply Fintype.sum_equiv E
      intro w
      have e := ht (w 0) (w 1) (w 2)
      have hw : ![w 0,w 1,w 2] = w := by funext i; fin_cases i <;> rfl
      rw [hw] at e
      simpa [E, tensorWordHeadTailEquiv, finTwoArrowEquiv] using congrArg (fun x : ℝ => x^2) e
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type]
private theorem coordinate_norm_matches (F : CoefficientSpace 3) (c : Vec) (O : M)
    (d h u : Vec) (hd : 0 < d 1) :
    coordinateL2Norm (outputCoordinates (normalizedQuadratic F c (frameMatrix O d))
      (normalizedCubic F c (frameMatrix O d)) d (normalizedLinearJet F c (frameMatrix O d))
      (d 0/d 1) (d 1/d 2) h u) = fullL2At F c O d h u := by
  apply (sq_eq_sq₀ (coordinateL2Norm_nonneg _)
    (coordinateL2Norm_nonneg _)).mp
  let B := frameMatrix O d
  let N := normalLinear (d 0/d 1) (d 1/d 2) u
  let T := affineFieldCoefficientMap 3 h N (affineCoefficientMap 3 c B F)
  have h0 := sum_one_words _ _ (rawField_linear F c B h N)
  have h1 := sum_two_words _ _ (rawField_quadratic F c B h N)
  have h2 := sum_three_words _ _ (rawField_cubic F c B h N)
  simp only [fullL2At, normalizedFieldJet]
  rw [normalized_rotation d u hd, physical_rotation d u hd,
    coordinateL2Norm_sq, coordinateL2Norm_sq]
  conv_rhs =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [jetSize, add_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    tensorHSNorm_sq, physicalEuclideanNorm, coordinateL2Norm_sq, matrixHS_sq,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  rw [show affineFieldCoefficientMap 3 h (normalLinear (d 0 / d 1) (d 1 / d 2) u)
    (affineCoefficientMap 3 c (frameMatrix O d) F) = T from rfl]
  rw [h0, h1, h2]
  simp only [outputCoordinates, Output.linear, Output.quadratic, Output.cubic, Output.translation,
    Output.rotation, augmentedDifferential]
  ring

private def euclideanPair (h u : Vec) : Bool × Fin 3 → ℝ
  | (false,i) => h i
  | (true,i) => u i

private theorem pair_norm (h u : Vec) :
    coordinateL2Norm (euclideanPair h u) = normalizedInputL2 h u := by
  apply (sq_eq_sq₀ (coordinateL2Norm_nonneg _) (coordinateL2Norm_nonneg _)).mp
  simp only [normalizedInputL2, coordinateL2Norm_sq, Fintype.sum_prod_type]
  rw [Fin.sum_univ_two]
  have eq : (Finset.univ : Finset Bool) = {false,true} := by decide
  rw [eq, Finset.sum_insert (by decide : false ∉ ({true} : Finset Bool)), Finset.sum_singleton]
  simp [euclideanPair, physicalEuclideanNorm, coordinateL2Norm_sq]

private theorem normalLinear_smul (r s a : ℝ) (u : Vec) :
    normalLinear r s (a • u) = a • normalLinear r s u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [normalLinear, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm,
    Matrix.smul_apply]

private theorem phys_smul (r s a : ℝ) (u : Vec) :
    physicalSkew r s (a • u) = a • physicalSkew r s u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [physicalSkew, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm,
    Matrix.smul_apply]

private theorem output_smul (Q : SymmetricTensor 2) (C : SymmetricTensor 3)
    (d ell h u : Vec) (r s a : ℝ) :
    outputCoordinates Q C d ell r s (a • h) (a • u) =
      a • outputCoordinates Q C d ell r s h u := by
  funext v
  rcases v with i | ⟨i,j⟩ | ⟨i,j,k⟩ | i | ⟨i,j⟩
  · change (quadraticMatrix Q *ᵥ (a • h) + (normalLinear r s (a • u))ᵀ *ᵥ ell) i = _
    simp only [Pi.smul_apply, normalLinear_smul, Matrix.mulVec_smul, Matrix.transpose_smul,
      Matrix.smul_mulVec_assoc, ← smul_add]
    rfl
  · change quadraticAction Q C (normalLinear r s (a • u)) (a • h) i j = _
    change _ = a * quadraticAction Q C (normalLinear r s u) h i j
    rw [normalLinear_smul]
    simp only [Pi.smul_apply, quadraticAction, Matrix.transpose_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum, mul_add]
  · change cubicAction C (normalLinear r s (a • u)) i j k = _
    change _ = a * cubicAction C (normalLinear r s u) i j k
    rw [normalLinear_smul]
    simp only [Pi.smul_apply, cubicAction, Matrix.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum, mul_add]
  · change (Matrix.diagonal d *ᵥ (a • h)) i = _
    rw [Matrix.mulVec_smul]
    rfl
  · change physicalSkew r s (a • u) i j = _
    rw [phys_smul]
    rfl

private theorem pair_smul (a : ℝ) (h u : Vec) :
    euclideanPair (a • h) (a • u) = a • euclideanPair h u := by
  funext i
  rcases i with ⟨b,j⟩
  cases b <;> rfl

private theorem least_to_frame (F : CoefficientSpace 3) (c : Vec) (O : M)
    (d : Vec) (hd : 0 < d 1) (σ : ℝ)
    (hσ : σ ≤ leastAugmentedSingularValue
      (normalizedQuadratic F c (frameMatrix O d)) (normalizedCubic F c (frameMatrix O d))
      d (normalizedLinearJet F c (frameMatrix O d)) (d 0/d 1) (d 1/d 2)) :
    ∀ h u, σ*normalizedInputL2 h u ≤ fullL2At F c O d h u := by
  intro h u
  rw [← pair_norm, ← coordinate_norm_matches F c O d h u hd]
  let v := coordinateL2Norm (euclideanPair h u)
  let Q := normalizedQuadratic F c (frameMatrix O d)
  let C := normalizedCubic F c (frameMatrix O d)
  let l := normalizedLinearJet F c (frameMatrix O d)
  let r := d 0/d 1
  let s := d 1/d 2
  by_cases hzero : v = 0
  · rw [show coordinateL2Norm (euclideanPair h u) = v from rfl, hzero, mul_zero]
    exact coordinateL2Norm_nonneg _
  · have hv : 0 < v := lt_of_le_of_ne (coordinateL2Norm_nonneg _) (Ne.symm hzero)
    let a := v⁻¹
    let w := euclideanPair (a • h) (a • u)
    have hw : coordinateL2Norm w = 1 := by
      rw [show w = a • euclideanPair h u from pair_smul _ _ _,
        coordinateL2Norm_smul, abs_of_pos (inv_pos.mpr hv)]
      exact inv_mul_cancel₀ hv.ne'
    have hh : coordinateL2Norm (outputCoordinates Q C d l r s (a • h) (a • u)) ∈
        ((fun z : Bool × Fin 3 → ℝ => coordinateL2Norm (outputCoordinates Q C d l r s
          (fun i => z (false,i)) (fun i => z (true,i)))) '' {z | coordinateL2Norm z = 1}) :=
      ⟨w, hw, rfl⟩
    have hbelow : BddBelow ((fun z : Bool × Fin 3 → ℝ =>
        coordinateL2Norm (outputCoordinates Q C d l r s
          (fun i => z (false,i)) (fun i => z (true,i)))) '' {z | coordinateL2Norm z = 1}) :=
      ⟨0, fun x hx => by obtain ⟨z,_,rfl⟩ := hx; exact coordinateL2Norm_nonneg _⟩
    have H := hσ.trans (csInf_le hbelow hh)
    rw [output_smul, coordinateL2Norm_smul, abs_of_pos (inv_pos.mpr hv)] at H
    have hmul := (le_div_iff₀ hv).mp (by simpa [a,div_eq_mul_inv,mul_comm] using H)
    exact hmul

private theorem relative_shape (d : Vec) (hd : ∀ i, 0 < d i) (hu : ∀ i, d i ≤ 1)
    (ho : Monotone d) : CompactShape d (d 0/d 1) (d 1/d 2) := by
  have h01 : d 0 ≤ d 1 := ho (by decide)
  have h12 : d 1 ≤ d 2 := ho (by decide)
  exact ⟨(hd 0).le,h01,h12,hu 2,div_nonneg (hd 0).le (hd 1).le,(div_le_one (hd 1)).2 h01,
    div_nonneg (hd 1).le (hd 2).le,(div_le_one (hd 2)).2 h12,(div_mul_cancel₀ _ (hd 1).ne').symm,
    (div_mul_cancel₀ _ (hd 2).ne').symm⟩

private theorem stop_of_psd (Q : SymmetricTensor 2) (C : SymmetricTensor 3) (d : Vec)
    (h : (jetMoment Q C + diagonal (fun i => (d i)^2)-1).PosSemidef) :
    momentStop Q C d := by
  intro v
  have p := h.2 v
  have he : diagonal (fun i => (d i)^2) = diagonal d * diagonal d := by
    rw [Matrix.diagonal_mul_diagonal]
    simp only [pow_two]
  rw [he] at p
  have hv : star v = v := by
    funext i
    rfl
  rw [hv, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at p
  apply sub_nonneg.mp
  have hdot : v ⬝ᵥ v = vectorSquare v := by simp [dotProduct, vectorSquare, pow_two]
  rwa [← hdot]

private theorem gap_from_minimum (lam : ℝ) (Q : SymmetricTensor 2) (C : SymmetricTensor 3)
    (d : Vec) (hlam : 0 ≤ lam) (hd : ∀ i, 0 < d i) (ho : Monotone d)
    (hM : jetMoment Q C = diagonal (momentEntry lam d))
    (hgap : ∀ i j : Fin 3, i < j → momentEntry lam d i - momentEntry lam d j ≥
      2*lam*(1-(d i/d j)^2)) : MomentGap Q C (d 0/d 1) (d 1/d 2) lam := by
  intro i j hij
  rw [hM, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  have h := hgap i j hij
  have hb (i j : Fin 3) (hij : i < j) : 0 ≤ 1-(d i/d j)^2 := by
    have p := div_nonneg (hd i).le (hd j).le
    have q := (div_le_one (hd j)).2 (ho hij.le)
    have hpow := pow_le_one₀ p q (n := 2)
    linarith
  have hw := mul_le_mul_of_nonneg_right (show lam ≤ 2*lam by linarith) (hb i j hij)
  have hs : (if i = 0 then if j = 1 then d 0/d 1 else (d 0/d 1)*(d 1/d 2)
      else d 1/d 2) = d i/d j := by
    fin_cases i <;> fin_cases j <;> simp_all [ratio13 d (hd 1)]
  rw [hs]
  exact hw.trans h

private theorem transport_bound (F : CoefficientSpace 3) (c : Vec) (B G : M)
    (A : ℝ) (hA : 1 ≤ A) (hG : ‖G‖ ≤ A) (n : ℕ) (hn : n ≤ 3) :
    tensorHSNorm (affineJetTensor F c (B*G) n) ≤
      (27*A)^3 * tensorHSNorm (affineJetTensor F c B n) := by
  rw [affineJetTensor_mul_frame]
  refine (tensor_pullback_HS_bound _ _).trans ?_
  apply mul_le_mul_of_nonneg_right _ (tensorHSNorm_nonneg _)
  exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hG (by norm_num)) n).trans
    (pow_le_pow_right₀ (by linarith) hn)

private theorem linearSize (F : CoefficientSpace 3) (c : Vec) (B : M) :
    physicalEuclideanNorm (normalizedLinearJet F c B) = tensorHSNorm (affineJetTensor F c B 1) := by
  apply (sq_eq_sq₀ (physicalEuclideanNorm_nonneg _) (tensorHSNorm_nonneg _)).mp
  rw [physicalEuclideanNorm, coordinateL2Norm_sq, tensorHSNorm_sq, sum_one_words]
  intro i
  rfl

private theorem ratio_transport (F : CoefficientSpace 3) (c : Vec) (B Bh : M)
    (hB : IsUnit B.det) (hBh : IsUnit Bh.det) (A : ℝ) (hA : 1 ≤ A)
    (hG : ‖B⁻¹ * Bh‖ ≤ A) (hGi : ‖(B⁻¹ * Bh)⁻¹‖ ≤ A) :
    let M₀ := (27*A)^3
    (tensorHSNorm (normalizedCubic F c Bh).val ≤ M₀*tensorHSNorm (normalizedCubic F c B).val ∧
      tensorHSNorm (normalizedCubic F c B).val ≤ M₀*tensorHSNorm (normalizedCubic F c Bh).val ∧
      physicalEuclideanNorm (normalizedLinearJet F c Bh) ≤ M₀*physicalEuclideanNorm (normalizedLinearJet F c B)) := by
  let G := B⁻¹ * Bh
  have h1 : B * G = Bh := by
    rw [show G = B⁻¹*Bh from rfl, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hB, Matrix.one_mul]
  have hU := (Matrix.isUnit_nonsing_inv_det _ hB).mul hBh
  have hGdet : IsUnit G.det := by
    simpa only [G, Matrix.det_mul] using hU
  have h2 : Bh * G⁻¹ = B := by
    rw [← h1, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hGdet, Matrix.mul_one]
  dsimp only
  constructor
  · change tensorHSNorm (affineJetTensor F c Bh 3) ≤ _
    rw [← h1]
    exact transport_bound F c B G A hA hG 3 le_rfl
  · constructor
    · change tensorHSNorm (affineJetTensor F c B 3) ≤ _
      calc
        _ = tensorHSNorm (affineJetTensor F c (Bh*G⁻¹) 3) := by rw [h2]
        _ ≤ _ := transport_bound F c Bh G⁻¹ A hA hGi 3 le_rfl
    · rw [linearSize, linearSize]
      calc
        _ = tensorHSNorm (affineJetTensor F c (B*G) 1) := by rw [h1]
        _ ≤ _ := transport_bound F c B G A hA hG 1 (by decide)

private theorem ordered_frame_det (O : M) (d : Vec) (hO : Oᵀ * O = 1) (hd : ∀ i, 0 < d i) :
    IsUnit (frameMatrix O d).det := by
  have ho := congrArg Matrix.det hO
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at ho
  have hh : O.det ≠ 0 := by intro hz; simp [hz] at ho
  rw [frameMatrix, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_three]
  exact (isUnit_iff_ne_zero.mpr hh).mul
    (((isUnit_iff_ne_zero.mpr (hd 0).ne').mul (isUnit_iff_ne_zero.mpr (hd 1).ne')).mul
      (isUnit_iff_ne_zero.mpr (hd 2).ne'))

/-- The two exact positive scales in II228. -/
def cubicCutoff (K : ℝ) := K ^ (-(1:ℝ)/3)
def linearCutoff (K : ℝ) := K ^ ((1:ℝ)/4)

private lemma large_parameter_scales (CX C0 R K E M₀ c₀ : ℝ)
    (hCX : 2 ≤ CX) (hC0 : 2 ≤ C0) (hR : 2 ≤ R) (hK : 1 ≤ K)
    (hE : 0 < E) (hM : 1 ≤ M₀) (hc₀ : 0 < c₀)
    (hKh : 8*(E*(C0*sourceLogScale CX 2)⁻¹)*M₀^2 ≤ K^((1:ℝ)/3))
    (hKl : M₀^2/c₀ ≤ K^((1:ℝ)/12))
    (hKlam : (sourceRegularization CX C0 2) ≤ K) :
    let lam := cubicRegularization CX C0 R K
    let η := cubicCutoff K
    let L := linearCutoff K
    0 < lam ∧ lam ≤ 1 ∧ 0 < η/M₀ ∧ η/M₀ ≤ 1 ∧ 1 ≤ L ∧
      E*lam*sourceLogScale CX R ≤ (η/M₀)^2/8 ∧
      M₀*η ≤ c₀/(M₀*L) ∧ K⁻¹ ^ (2:ℕ) ≤ η/K := by
  dsimp only
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hM0 : 0 < M₀ := zero_lt_one.trans_le hM
  have hC00 : 0 < C0 := by linarith
  have hR0 : 0 < sourceLogScale CX R := sourceLogScale_pos CX R hCX hR
  have hR2 : 0 < sourceLogScale CX 2 := sourceLogScale_pos CX 2 hCX (by norm_num)
  have hlam : 0 < cubicRegularization CX C0 R K :=
    cubicRegularization_pos CX C0 R K hCX hC0 hR hK
  have hlam1 : cubicRegularization CX C0 R K ≤ 1 := by
    unfold cubicRegularization
    apply (div_le_one (mul_pos hC00 (sq_pos_of_pos hR0))).2
    have hs : K⁻¹ ≤ C0*(sourceLogScale CX 2)^2 := by
      have hh := (inv_le_inv₀ hK0
        (sourceRegularization_pos CX C0 2 hCX hC0 (by norm_num))).2 hKlam
      rwa [sourceRegularization, inv_inv] at hh
    exact hs.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR2.le
      (sourceLogScale_monotone_from_two CX R hCX hR) 2) hC00.le)
  have hη0 : 0 < cubicCutoff K := Real.rpow_pos_of_pos hK0 _
  have hη1 : cubicCutoff K ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hK (by norm_num)
  have hL : 1 ≤ linearCutoff K := Real.one_le_rpow hK (by norm_num)
  refine ⟨hlam,hlam1,div_pos hη0 hM0,(div_le_one hM0).2 (hη1.trans hM),hL,?_,?_,?_⟩
  · have hx : cubicRegularization CX C0 R K = K⁻¹ * sourceRegularization CX C0 R := by
      rw [cubicRegularization, sourceRegularization, div_eq_mul_inv]
    have hbound : E*cubicRegularization CX C0 R K*sourceLogScale CX R ≤
        (E*(C0*sourceLogScale CX 2)⁻¹)/K := by
      rw [hx, show E * (K⁻¹ * sourceRegularization CX C0 R) * sourceLogScale CX R =
        (E/K) * (sourceRegularization CX C0 R * sourceLogScale CX R) by ring]
      convert mul_le_mul_of_nonneg_left
        (sourceRegularization_scale_bound CX C0 hCX hC0 R hR) (show 0 ≤ E/K by positivity) using 1
      ring
    refine hbound.trans ?_
    have hz : K ^ ((1:ℝ)/3)/K = (cubicCutoff K)^2 := by
      unfold cubicCutoff
      rw [← Real.rpow_natCast, ← Real.rpow_mul hK0.le]
      calc
        K^((1:ℝ)/3)/K = K^((1:ℝ)/3-1) := by
          rw [Real.rpow_sub hK0,Real.rpow_one]
        _ = _ := by norm_num
    have hk := mul_le_mul_of_nonneg_right hKh (inv_nonneg.mpr hK0.le)
    have hkey : 8*(E*(C0*sourceLogScale CX 2)⁻¹)/K * M₀^2 ≤ (cubicCutoff K)^2 := by
      rw [← hz, div_eq_mul_inv]
      convert hk using 1
      ring
    rw [div_pow]
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 8)).2
    apply (le_div_iff₀ (sq_pos_of_pos hM0)).2
    convert hkey using 1
    ring
  · have hz : cubicCutoff K * linearCutoff K = (K ^ ((1:ℝ)/12))⁻¹ := by
      unfold cubicCutoff linearCutoff
      rw [← Real.rpow_add hK0, ← Real.rpow_neg hK0.le]
      norm_num
    have hpos : 0 < K ^ ((1:ℝ)/12) := Real.rpow_pos_of_pos hK0 _
    apply (le_div_iff₀ (mul_pos hM0 (zero_lt_one.trans_le hL))).2
    rw [show M₀ * cubicCutoff K * (M₀ * linearCutoff K) =
      M₀^2*(cubicCutoff K * linearCutoff K) by ring, hz, ← div_eq_mul_inv]
    apply (div_le_iff₀ hpos).2
    exact (div_le_iff₀ hc₀).1 hKl |>.trans_eq (mul_comm _ _)
  · calc
      K⁻¹ ^ (2:ℕ) = K ^ (-2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_neg_one K, ← Real.rpow_mul hK0.le]
        norm_num
      _ ≤ K ^ (-(1:ℝ)/3 - 1) := Real.rpow_le_rpow_of_exponent_le hK (by norm_num)
      _ = cubicCutoff K / K := by rw [Real.rpow_sub hK0, Real.rpow_one]; rfl

private theorem threshold_constants (T_h T_l : ℝ) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K ≥ K₀,
      T_h ≤ K^((1:ℝ)/3) ∧ T_l ≤ K^((1:ℝ)/12) := by
  let S := max 1 (max T_h T_l)
  have hS : 1 ≤ S := le_max_left _ _
  refine ⟨S^12, one_le_pow₀ hS,?_⟩
  intro K hK
  have hK1 : 1 ≤ K := (one_le_pow₀ hS).trans hK
  have hq : S ≤ K^((1:ℝ)/12) := by
    have h := Real.rpow_le_rpow (pow_nonneg (zero_le_one.trans hS) 12) hK
      (by norm_num : (0:ℝ) ≤ 1/12)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hS)] at h
    norm_num at h
    exact h
  have hp := Real.rpow_le_rpow_of_exponent_le hK1
    (by norm_num : (1:ℝ)/12 ≤ 1/3)
  exact ⟨(le_max_left T_h T_l).trans ((le_max_right _ _).trans (hq.trans hp)),
    (le_max_right T_h T_l).trans ((le_max_right _ _).trans hq)⟩

private theorem high_exponent (K η M₀ a : ℝ) (hK : 1 ≤ K)
    (hM : 0 < M₀) (ha : 0 ≤ a) (A₂ A : ℕ) (hA : 2*A₂ ≤ A)
    (hshape : K⁻¹^(2:ℕ) ≤ η/K) :
    (a / M₀^(2*A₂)) * K⁻¹^A ≤ a*((η/M₀)/(M₀*K))^A₂ := by
  have hk : 0 < K := zero_lt_one.trans_le hK
  have z : (η/M₀)/(M₀*K) = (η/K) / M₀^2 := by
    simp [div_eq_mul_inv, mul_inv, mul_comm, mul_left_comm, mul_assoc, pow_two]
  have h1 : K⁻¹^A ≤ (K⁻¹^2)^A₂ := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (inv_nonneg.mpr hk.le) (inv_le_one_of_one_le₀ hK) hA
  rw [z, div_pow, ← pow_mul]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  calc
    _ ≤ (a / M₀^(2*A₂)) * (η/K)^A₂ := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hshape _) (by positivity)
    _ = _ := by ring

private theorem low_exponent (lam L M₀ a : ℝ) (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hL : 1 ≤ L) (hM : 0 < M₀) (ha : 0 ≤ a) (A₃ A : ℕ) (hA : A₃ ≤ A) :
    (a/M₀^A₃)*(lam/L)^A ≤ a*(lam/(M₀*L))^A₃ := by
  have hL0 := zero_lt_one.trans_le hL
  have hq : lam/(M₀*L) = (lam/L)/M₀ := by
    simp [div_eq_mul_inv, mul_inv, mul_comm, mul_left_comm, mul_assoc]
  rw [hq]
  nth_rewrite 2 [div_pow]
  calc
    _ ≤ (a/M₀^A₃)*(lam/L)^A₃ := by
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (div_nonneg hlam hL0.le)
          ((div_le_one hL0).2 (hlam1.trans hL)) hA) (by positivity)
    _ = _ := by ring

private theorem large_threshold_branch
    (F : CoefficientSpace 3) (c : Vec) (O Oh : M) (d dh : Vec)
    (Astar : ℝ) (hAstar : 1 ≤ Astar)
    (hO : Oᵀ*O = 1) (hOh : Ohᵀ*Oh = 1)
    (hd : ∀ i, 0 < d i) (hdh : ∀ i, 0 < dh i) (hord : Monotone d) (hordh : Monotone dh)
    (hG : ‖(frameMatrix O d)⁻¹ * frameMatrix Oh dh‖ ≤ Astar)
    (hGi : ‖((frameMatrix O d)⁻¹ * frameMatrix Oh dh)⁻¹‖ ≤ Astar)
    (B Bh : M) (hBh : Bh = frameMatrix Oh dh)
    (Qh : SymmetricTensor 2) (Ch : SymmetricTensor 3) (lh : Vec)
    (hQh : Qh = normalizedQuadratic F c Bh)
    (hCh : Ch = normalizedCubic F c Bh)
    (hlh' : lh = normalizedLinearJet F c Bh)
    (r s : ℝ) (hr : r = dh 0/dh 1) (hs : s = dh 1/dh 2)
    (M₀ : ℝ) (hM : 1 ≤ M₀) (hM0 : 0 < M₀)
    (hsmallLinear : physicalEuclideanNorm lh ≤ M₀*physicalEuclideanNorm (normalizedLinearJet F c B))
    (a b kappa : ℝ) (ha : 0 < a)
    (hkappa' : kappa = 1/((18*Astar^2)*(27*Astar)^3)/10)
    (hkappa : 0 < kappa)
    (K η : ℝ) (hK1 : 1 ≤ K) (hη : 0 < η/M₀)
    (hPow : K⁻¹^(2:ℕ) ≤ η/K)
    (A₂ A : ℕ) (hExpo : 2*A₂ ≤ A) (hConst : b ≤ a/M₀^(2*A₂))
    (hC : tensorHSNorm (normalizedCubic F c B).val ≤ M₀*tensorHSNorm Ch.val)
    (hClo : η ≤ tensorHSNorm (normalizedCubic F c B).val)
    (hlinear : physicalEuclideanNorm (normalizedLinearJet F c B) ≤ K)
    (hBal : ‖jetMoment Qh Ch + diagonal dh * diagonal dh - 1‖ ≤ (η/M₀)^2/8)
    (hThreshold : 1 ≤ M₀*K → physicalEuclideanNorm lh ≤ M₀*K →
      η/M₀ ≤ tensorHSNorm Ch.val →
      ‖jetMoment Qh Ch + diagonal dh * diagonal dh - 1‖ ≤ (η/M₀)^2/8 →
      a*((η/M₀)/(M₀*K))^A₂ ≤ leastAugmentedSingularValue Qh Ch dh lh r s) :
    ∀ h u, ((kappa*b)*K⁻¹^A)*normalizedInputL2 h u ≤ fullL2At F c O d h u := by
  have hC' : η/M₀ ≤ tensorHSNorm Ch.val := by
    rw [div_le_iff₀ hM0]
    exact hClo.trans (hC.trans_eq (mul_comm _ _))
  have hH : 1 ≤ M₀*K := by nlinarith [mul_nonneg (sub_nonneg.mpr hM) (sub_nonneg.mpr hK1)]
  have hlh : physicalEuclideanNorm lh ≤ M₀*K :=
    hsmallLinear.trans (mul_le_mul_of_nonneg_left hlinear hM0.le)
  let σ := a*((η/M₀)/(M₀*K))^A₂
  have hσ : 0 ≤ σ := mul_nonneg ha.le (pow_nonneg (div_nonneg hη.le (zero_lt_one.trans_le hH).le) _)
  have hleast := hThreshold hH hlh hC' hBal
  have hs' : σ ≤ leastAugmentedSingularValue
      (normalizedQuadratic F c (frameMatrix Oh dh)) (normalizedCubic F c (frameMatrix Oh dh))
      dh (normalizedLinearJet F c (frameMatrix Oh dh)) (dh 0/dh 1) (dh 1/dh 2) := by
    simpa only [hQh,hCh,hlh',hr,hs,hBh] using hleast
  have hf := least_to_frame F c Oh dh (hdh 1) σ hs'
  have hh := (pointwise_comparison_exact_frame_l2 Astar σ hAstar hσ F c O Oh d dh
    hO hOh hd hdh hord hordh hG hGi).1 hf
  have hσ' : b*K⁻¹^A ≤ σ := by
    refine (mul_le_mul_of_nonneg_right hConst (by positivity)).trans ?_
    exact high_exponent K η M₀ a hK1 hM0 ha.le A₂ A hExpo hPow
  intro h u
  have hnorm : 0 ≤ normalizedInputL2 h u := coordinateL2Norm_nonneg _
  have h0 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ' hkappa.le) hnorm
  rw [hkappa'] at h0
  have h1 := h0.trans (hh h u)
  simpa only [hkappa',mul_assoc] using h1

private theorem small_threshold_branch
    (F : CoefficientSpace 3) (c : Vec) (O Oh : M) (d dh : Vec)
    (Astar : ℝ) (hAstar : 1 ≤ Astar)
    (hO : Oᵀ*O = 1) (hOh : Ohᵀ*Oh = 1)
    (hd : ∀ i, 0 < d i) (hdh : ∀ i, 0 < dh i) (hord : Monotone d) (hordh : Monotone dh)
    (hG : ‖(frameMatrix O d)⁻¹ * frameMatrix Oh dh‖ ≤ Astar)
    (hGi : ‖((frameMatrix O d)⁻¹ * frameMatrix Oh dh)⁻¹‖ ≤ Astar)
    (B Bh : M) (hBh : Bh = frameMatrix Oh dh)
    (Qh : SymmetricTensor 2) (Ch : SymmetricTensor 3) (lh : Vec)
    (hQh : Qh = normalizedQuadratic F c Bh)
    (hCh : Ch = normalizedCubic F c Bh)
    (hlh' : lh = normalizedLinearJet F c Bh)
    (r s : ℝ) (hr : r = dh 0/dh 1) (hs : s = dh 1/dh 2)
    (M₀ : ℝ) (hM : 1 ≤ M₀) (hM0 : 0 < M₀)
    (hsmallLinear : physicalEuclideanNorm lh ≤ M₀*physicalEuclideanNorm (normalizedLinearJet F c B))
    (a b kappa : ℝ) (ha : 0 < a)
    (hkappa' : kappa = 1/((18*Astar^2)*(27*Astar)^3)/10)
    (hkappa : 0 < kappa)
    (lam L η c₀ : ℝ) (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hL : 1 ≤ L)
    (hProd : M₀*η ≤ c₀/(M₀*L))
    (A₃ A : ℕ) (hExpo : A₃ ≤ A) (hConst : b ≤ a/M₀^A₃)
    (hChbound : tensorHSNorm Ch.val ≤ M₀*tensorHSNorm (normalizedCubic F c B).val)
    (hClo : tensorHSNorm (normalizedCubic F c B).val ≤ η)
    (hlinear : physicalEuclideanNorm (normalizedLinearJet F c B) ≤ L)
    (hThreshold : 1 ≤ M₀*L → physicalEuclideanNorm lh ≤ M₀*L →
      tensorHSNorm Ch.val ≤ c₀/(M₀*L) →
      a*(lam/(M₀*L))^A₃ ≤ leastAugmentedSingularValue Qh Ch dh lh r s) :
    ∀ h u, ((kappa*b)*(lam/L)^A)*normalizedInputL2 h u ≤ fullL2At F c O d h u := by
  have hC' : tensorHSNorm Ch.val ≤ c₀/(M₀*L) :=
    (hChbound.trans (mul_le_mul_of_nonneg_left hClo hM0.le)).trans hProd
  have hH : 1 ≤ M₀*L := by nlinarith [mul_nonneg (sub_nonneg.mpr hM) (sub_nonneg.mpr hL)]
  have hlh : physicalEuclideanNorm lh ≤ M₀*L :=
    hsmallLinear.trans (mul_le_mul_of_nonneg_left hlinear hM0.le)
  let σ := a*(lam/(M₀*L))^A₃
  have hσ : 0 ≤ σ := by dsimp [σ]; positivity
  have hleast := hThreshold hH hlh hC'
  have hs' : σ ≤ leastAugmentedSingularValue
      (normalizedQuadratic F c (frameMatrix Oh dh)) (normalizedCubic F c (frameMatrix Oh dh))
      dh (normalizedLinearJet F c (frameMatrix Oh dh)) (dh 0/dh 1) (dh 1/dh 2) := by
    simpa only [hQh,hCh,hlh',hr,hs,hBh] using hleast
  have hf := least_to_frame F c Oh dh (hdh 1) σ hs'
  have hh := (pointwise_comparison_exact_frame_l2 Astar σ hAstar hσ F c O Oh d dh
    hO hOh hd hdh hord hordh hG hGi).1 hf
  have hσ' : b*(lam/L)^A ≤ σ := by
    refine (mul_le_mul_of_nonneg_right hConst (by positivity)).trans ?_
    exact low_exponent lam L M₀ a hlam.le hlam1 hL hM0 ha.le A₃ A hExpo
  intro h u
  have hnorm : 0 ≤ normalizedInputL2 h u := coordinateL2Norm_nonneg _
  have h0 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ' hkappa.le) hnorm
  rw [hkappa'] at h0
  have h1 := h0.trans (hh h u)
  simpa only [hkappa',mul_assoc] using h1

/-- Paper II II457–465 for the actual full degree-three derivative at each
ordered frame comparable to the genuine minimizer at the same center. -/
theorem differential_bounds_at_comparable_frames
    (hQE : PublishedRealSemialgebraicity) (hLoj : PublishedCompactLojasiewicz)
    (X : Set PhysicalSpace) (hX : Bornology.IsBounded X)
    (CX C0 Astar : ℝ) (hCX : 2 ≤ CX) (hC0 : 2 ≤ C0) (hAstar : 1 ≤ Astar) :
    ∃ K₀ a : ℝ, 1 ≤ K₀ ∧ 0 < a ∧ ∃ A : ℕ, 0 < A ∧
    ∀ (R K : ℝ), 2 ≤ R → K₀ ≤ K → ∀ F : CoefficientSpace 3,
      coefficientEuclideanNorm F ≤ 2*R → ∀ c ∈ X,
      ∀ (O Oh : M) (d dh : Vec), Oᵀ*O = 1 → Ohᵀ*Oh = 1 →
        (∀ i, 0 < d i) → (∀ i, 0 < dh i) → Monotone d → Monotone dh →
        ∀ (Bh : PositiveFrame), Bh.val = frameMatrix Oh dh →
      let lam := cubicRegularization CX C0 R K
      let B := frameMatrix O d
      let G := B⁻¹ * Bh.val
      (∀ D : PositiveFrame, FrameEnergy F c lam Bh.val ≤ FrameEnergy F c lam D.val) →
      ‖G‖ ≤ Astar → ‖G⁻¹‖ ≤ Astar →
      let η := cubicCutoff K
      let L := linearCutoff K
      let cNorm := tensorHSNorm (normalizedCubic F c B).val
      let lNorm := physicalEuclideanNorm (normalizedLinearJet F c B)
      ((η ≤ cNorm → lNorm ≤ K → ∀ h u, (a*K⁻¹^A)*normalizedInputL2 h u ≤ fullL2At F c O d h u) ∧
        (cNorm ≤ η → lNorm ≤ L →
        ∀ h u, (a*(lam/L)^A)*normalizedInputL2 h u ≤ fullL2At F c O d h u)) := by
  obtain ⟨cX,Cjet,E,hcX,hjet,hE,hu⟩ :=
    cubic_minimizer_uniform_bounds X hX CX C0 hCX hC0
  obtain ⟨c₀,hc₀,a,A₂,A₃,ha,h₂,h₃,hth⟩ :=
    polynomial_dependence_on_thresholds hQE hLoj Cjet
  let M₀ := (27*Astar)^3
  have hM : 1 ≤ M₀ := one_le_pow₀ (by linarith)
  have hM0 := zero_lt_one.trans_le hM
  let A := max (2*A₂) A₃
  have hA : 0 < A := h₃.trans_le (le_max_right _ _)
  let kappa := 1 / ((18*Astar^2)*(27*Astar)^3) / 10
  have ha0 : 0 < Astar := zero_lt_one.trans_le hAstar
  have hkappa : 0 < kappa := by unfold kappa; positivity
  let b := min (a/M₀^(2*A₂)) (a/M₀^A₃)
  have hb : 0 < b := lt_min (by positivity) (by positivity)
  obtain ⟨K₁,hK₁,hconst⟩ :=
    threshold_constants (8*(E*(C0*sourceLogScale CX 2)⁻¹)*M₀^2) (M₀^2/c₀)
  let K₀ := max K₁ (sourceRegularization CX C0 2)
  have hK₀ : 1 ≤ K₀ := hK₁.trans (le_max_left _ _)
  refine ⟨K₀,kappa*b,hK₀,mul_pos hkappa hb,A,hA,?_⟩
  intro R K hR hK F hF c hc O Oh d dh hO hOh hd hdh hord hordh Bh hBhr
  dsimp only
  intro hmin hG hGi
  let lam := cubicRegularization CX C0 R K
  let L := linearCutoff K
  let η := cubicCutoff K
  let B := frameMatrix O d
  have hK1 : 1 ≤ K := hK₀.trans hK
  obtain ⟨hKh,hKl⟩ := hconst K ((le_max_left _ _).trans hK)
  have hKlam : sourceRegularization CX C0 2 ≤ K := (le_max_right _ _).trans hK
  obtain ⟨hlam,hlam1,hη,hη1,hL,hbalScale,hProd,hPow⟩ :=
    large_parameter_scales CX C0 R K E M₀ c₀ hCX hC0 hR hK1 hE hM hc₀ hKh hKl hKlam
  have hgram : Bh.valᵀ*Bh.val = diagonal (fun i => (dh i)^2) := by
    rw [hBhr, frameMatrix, Matrix.transpose_mul, Matrix.diagonal_transpose]
    calc
      _ = diagonal dh * (Ohᵀ*Oh) * diagonal dh := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hOh, Matrix.mul_one, Matrix.diagonal_mul_diagonal]; simp [pow_two]
  obtain ⟨_,_,hjets,hbal0⟩ := hu R K hR hK1 F hF c hc Bh hmin
  obtain ⟨hdu,hMdiag,hPSD,hgap⟩ :=
    cubic_ordered_moment_of_minimum F c lam hlam.le Bh hmin dh hdh hordh hgram
  let Qh := normalizedQuadratic F c Bh.val
  let Ch := normalizedCubic F c Bh.val
  let lh := normalizedLinearJet F c Bh.val
  let r := dh 0/dh 1
  let s := dh 1/dh 2
  have hshape : CompactShape dh r s := relative_shape dh hdh hdu hordh
  have hBal : ‖jetMoment Qh Ch + diagonal dh * diagonal dh - 1‖ ≤ (η/M₀)^2/8 := by
    rw [Matrix.diagonal_mul_diagonal]
    simp only [← pow_two, ← hgram]
    exact hbal0.trans hbalScale
  have hdiag (i j : Fin 3) (hij : i ≠ j) : jetMoment Qh Ch i j = 0 := by
    rw [hMdiag]
    exact Matrix.diagonal_apply_ne _ hij
  have hstop := stop_of_psd Qh Ch dh hPSD
  have hgap' := gap_from_minimum lam Qh Ch dh hlam.le hdh hordh hMdiag hgap
  have hBdet := ordered_frame_det O d hO hd
  have hBhdet : IsUnit Bh.val.det := isUnit_iff_ne_zero.mpr Bh.property.ne'
  obtain ⟨hCh,hC,hsmallLinear⟩ := ratio_transport F c B Bh.val hBdet hBhdet Astar hAstar hG hGi
  rw [hBhr] at hG hGi
  constructor
  · intro hClo hlinear
    refine large_threshold_branch F c O Oh d dh Astar hAstar hO hOh hd hdh hord hordh hG hGi
      B Bh.val hBhr Qh Ch lh rfl rfl rfl r s rfl rfl M₀ hM hM0 hsmallLinear
      a b kappa ha rfl hkappa K η hK1 hη hPow A₂ A (le_max_left _ _) (min_le_left _ _)
      hC hClo hlinear hBal ?_
    exact fun hH hl hc hb => (hth Qh Ch dh lh r s (M₀*K) hjets hshape hH hl).1
      (η/M₀) hη hη1 hc hb
  · intro hClo hlinear
    refine small_threshold_branch F c O Oh d dh Astar hAstar hO hOh hd hdh hord hordh hG hGi
      B Bh.val hBhr Qh Ch lh rfl rfl rfl r s rfl rfl M₀ hM hM0 hsmallLinear
      a b kappa ha rfl hkappa lam L η c₀ hlam hlam1 hL hProd A₃ A
      (le_max_right _ _) (min_le_right _ _) hCh hClo hlinear ?_
    exact fun hH hl hc => (hth Qh Ch dh lh r s (M₀*L) hjets hshape hH hl).2
      lam hlam hlam1 hc hstop hdiag hgap'

end PaperII.EligibleDifferential
