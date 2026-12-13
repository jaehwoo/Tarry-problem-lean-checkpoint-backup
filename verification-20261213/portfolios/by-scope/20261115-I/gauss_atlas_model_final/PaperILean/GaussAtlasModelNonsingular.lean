import PaperILean.GaussAtlasModelMatrix

/-! The selected quadratic model determinant, with its normal and graph
row scaling. The mixed chart allows the tangential quadratic term in the
other reference axis. -/

noncomputable section
namespace PaperI.GaussAtlas

open MvPolynomial StrongAtlas StrongAtlasActualConstantColumn
open StrongAtlasFixedInjectivity (BiPoly rowExponent)
open IteratedNormalFiltrationBasis (FullIndex)
open NormalFiltrationComplete (Orders fullRowEquiv normalMatrix factorialFactor tau)
open scoped BigOperators

theorem baseMatrix_eq_saved (k : ℕ) (w : Bool) (A B C' : ℝ) :
    (modelBaseMatrix k w A B (if w then C' else 0)).submatrix (fullRowEquiv k) id =
      normalMatrix w k A B C' := by
  ext c d
  change modelBaseMatrix k w A B (if w then C' else 0) (fullRowEquiv k c) d = _
  let a := fullRowEquiv k c
  change modelBaseMatrix k w A B (if w then C' else 0) a d = _
  have hp : rowPair w a = NormalFiltrationComplete.rowPair w a.2 := by cases w <;> rfl
  simp only [modelBaseMatrix,readPoly,hp,normalMatrix,NormalFiltrationComplete.normalCoefficient]
  change _ = coeff _ (WeightedQuadraticRestriction.restriction A B
    (NormalFiltrationComplete.graphC w C') (NormalFiltrationAction.normalDerivative a.1.val
      (QuadraticGridRestriction.sourceMonomial d.val)))
  simp only [modelRestriction,substitutedRestriction,fullPolynomial_single]
  cases w <;> rfl

theorem baseMatrix_det_eq_saved (k : ℕ) (w : Bool) (A B C' : ℝ) :
    atlasDet (coefficientGauge k) (modelBaseMatrix k w A B (if w then C' else 0)) =
      (normalMatrix w k A B C').det := by
  let M := modelBaseMatrix k w A B (if w then C' else 0)
  let e := fullRowEquiv k
  calc
    atlasDet (coefficientGauge k) M = ((M.submatrix id e.symm).submatrix e e).det :=
      (Matrix.det_submatrix_equiv_self e _).symm
    _ = (M.submatrix e id).det := by
      simp only [Matrix.submatrix_submatrix,Function.comp_def,Equiv.symm_apply_apply]
      rfl
    _ = _ := congrArg Matrix.det (baseMatrix_eq_saved k w A B C')

theorem factorialFactor_pos (k : ℕ) : 0 < factorialFactor k := by
  unfold factorialFactor
  exact Finset.prod_pos fun a _ => pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos a.val)) _

theorem weighted_base_det_abs (k : ℕ) (A B C' : ℝ) :
    |atlasDet (coefficientGauge k) (modelBaseMatrix k true A B C')| =
      factorialFactor k * |A| ^ tau k := by
  exact (congrArg abs (baseMatrix_det_eq_saved k true A B C')).trans
    ((NormalFiltrationComplete.normal_filtration_stage k).2.2.2.2.1 A B C')

theorem grid_base_det_abs (k : ℕ) (A B : ℝ) :
    |atlasDet (coefficientGauge k) (modelBaseMatrix k false A B 0)| =
      factorialFactor k * |B| ^ tau k := by
  exact (congrArg abs (baseMatrix_det_eq_saved k false A B 0)).trans
    ((NormalFiltrationComplete.normal_filtration_stage k).2.2.2.1 A B)

theorem base_det_ne_zero (k : ℕ) (w : Bool) (A B C' : ℝ)
    (h : (if w then A else B) ≠ 0) :
    atlasDet (coefficientGauge k) (modelBaseMatrix k w A B (if w then C' else 0)) ≠ 0 := by
  apply abs_pos.mp
  cases w
  · rw [if_neg Bool.false_ne_true,grid_base_det_abs]
    exact mul_pos (factorialFactor_pos k) (pow_pos (abs_pos.mpr h) _)
  · rw [if_pos rfl,weighted_base_det_abs]
    exact mul_pos (factorialFactor_pos k) (pow_pos (abs_pos.mpr h) _)

end PaperI.GaussAtlas

namespace PaperI.GaussAtlas

open MvPolynomial StrongAtlas StrongAtlasActualConstantColumn
open StrongAtlasFixedInjectivity (BiPoly rowExponent)
open IteratedNormalFiltrationBasis (FullIndex)
open NormalFiltrationComplete (Orders factorialFactor tau)
open scoped BigOperators

private def mixedWeights : Fin 2 → ℕ := ![1,2]

private theorem mixedMonomial_homogeneous (B : ℝ) :
    (quadraticGraph 0 B 0).IsWeightedHomogeneous mixedWeights 3 := by
  have h := ((isWeightedHomogeneous_C mixedWeights B).mul
    (isWeightedHomogeneous_X ℝ mixedWeights (0 : Fin 2))).mul
    (isWeightedHomogeneous_X ℝ mixedWeights (1 : Fin 2))
  simpa [quadraticGraph,mixedWeights] using h

private theorem mixedError_homogeneous (B C' : ℝ) :
    (quadraticGraph 0 B C' - quadraticGraph 0 B 0).IsWeightedHomogeneous mixedWeights 4 := by
  have h := (isWeightedHomogeneous_C mixedWeights C').mul
    ((isWeightedHomogeneous_X ℝ mixedWeights (1 : Fin 2)).pow 2)
  simpa [quadraticGraph,mixedWeights,add_sub_cancel_left] using h

private def mixedRowGrade {k : ℕ} (a : Rows k) : ℕ :=
  3*a.1.val + (rowPair false a).1 + 2*(rowPair false a).2

private def mixedColGrade {k : ℕ} (c : FullIndex k) : ℕ :=
  3*c.val 0 + c.val 1 + 2*c.val 2

private theorem mixed_exp_grade {k : ℕ} (a : Rows k) :
    Finsupp.weight mixedWeights (rowExponent (rowPair false a).1 (rowPair false a).2) +
       3*a.1.val = mixedRowGrade a := by
  rw [weight_rowExponent]
  simp only [mixedWeights,Matrix.cons_val_zero,Matrix.cons_val_one,mul_one,mul_comm _ (2:ℕ),mixedRowGrade]
  omega

private theorem mixedBase_exact_grade (k : ℕ) (B : ℝ) (a : Rows k) (c : FullIndex k)
    (h : mixedRowGrade a ≠ mixedColGrade c) : modelBaseMatrix k false 0 B 0 a c = 0 := by
  unfold modelBaseMatrix readPoly
  rw [modelRestriction_expansion]
  by_cases hr : a.1.val ≤ c.val 0
  · have hQ := (((mixedMonomial_homogeneous B).pow (c.val 0-a.1.val)).mul
        ((isWeightedHomogeneous_X ℝ mixedWeights (0 : Fin 2)).pow (c.val 1))).mul
        ((isWeightedHomogeneous_X ℝ mixedWeights (1 : Fin 2)).pow (c.val 2))
    have eh := mixed_exp_grade a
    have he : Finsupp.weight mixedWeights (rowExponent (rowPair false a).1 (rowPair false a).2) ≠
        (c.val 0 - a.1.val) • (3:ℕ) + c.val 1 • mixedWeights 0 + c.val 2 • mixedWeights 1 := by
      intro heq
      apply h
      rw [← eh,heq]
      simp only [mixedWeights,Matrix.cons_val_zero,Matrix.cons_val_one,nsmul_eq_mul,mul_one,Nat.cast_id,
        mixedColGrade]
      omega
    rw [coeff_C_mul,hQ.coeff_eq_zero _ he,mul_zero]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hr),Nat.cast_zero,map_zero,zero_mul,coeff_zero]

private theorem mixedError_weight (k : ℕ) (B C' : ℝ) (a : Rows k) (c : FullIndex k)
    (hr : a.1.val ≤ c.val 0) :
    WeightAtLeast mixedWeights (mixedColGrade c-3*a.1.val+1)
      (modelRestriction k a.1.val 0 B C' c - modelRestriction k a.1.val 0 B 0 c) := by
  have hBase := weightAtLeast_of_homogeneous _ _ _ (mixedMonomial_homogeneous B)
  have hErr := weightAtLeast_of_homogeneous _ _ _ (mixedError_homogeneous B C')
  have hAll : WeightAtLeast mixedWeights 3 (quadraticGraph 0 B C') := by
    have he : quadraticGraph 0 B C' = (quadraticGraph 0 B C'-quadraticGraph 0 B 0) +
        quadraticGraph 0 B 0 := (sub_add_cancel _ _).symm
    rw [he]
    exact weightAtLeast_add (weightAtLeast_mono hErr (by decide : 3 ≤ 4)) hBase
  have hpow := weightAtLeast_pow_sub_pow hAll hBase hErr (c.val 0 - a.1.val)
  have hY := weightAtLeast_pow (weightAtLeast_X mixedWeights 0) (c.val 1)
  have hZ := weightAtLeast_pow (weightAtLeast_X mixedWeights 1) (c.val 2)
  have hprod := weightAtLeast_mul (weightAtLeast_mul
    (weightAtLeast_mul (weightAtLeast_of_homogeneous _ _ _ (isWeightedHomogeneous_C mixedWeights
      ((c.val 0).descFactorial a.1.val : ℝ))) hpow) hY) hZ
  rw [modelRestriction_expansion,modelRestriction_expansion]
  rw [show C ((c.val 0).descFactorial a.1.val : ℝ) *
      (quadraticGraph 0 B C' ^ (c.val 0 - a.1.val) * X 0 ^ c.val 1 * X 1 ^ c.val 2) -
    C ((c.val 0).descFactorial a.1.val : ℝ) *
      (quadraticGraph 0 B 0 ^ (c.val 0 - a.1.val) * X 0 ^ c.val 1 * X 1 ^ c.val 2) =
    C ((c.val 0).descFactorial a.1.val : ℝ) *
      (quadraticGraph 0 B C' ^ (c.val 0-a.1.val) - quadraticGraph 0 B 0 ^ (c.val 0-a.1.val)) *
      X 0 ^ c.val 1 * X 1 ^ c.val 2 by ring]
  convert hprod using 1
  simp only [mixedWeights,Matrix.cons_val_zero,Matrix.cons_val_one,one_mul,mixedColGrade]
  omega

theorem mixed_base_det_eq (k : ℕ) (B C' : ℝ) (hB : B ≠ 0) :
    atlasDet (coefficientGauge k) (modelBaseMatrix k false 0 B C') =
      atlasDet (coefficientGauge k) (modelBaseMatrix k false 0 B 0) := by
  have hBase : atlasDet (coefficientGauge k) (modelBaseMatrix k false 0 B 0) ≠ 0 :=
    base_det_ne_zero k false 0 B 0 hB
  have hsum := total_grade_eq_of_nonsingular_model (coefficientGauge k) _ mixedRowGrade mixedColGrade
    hBase (mixedBase_exact_grade k B)
  apply atlasDet_eq_of_grade_transfer (coefficientGauge k) _ _ mixedRowGrade mixedColGrade hsum
  · intro a c h
    have h0 := mixedBase_exact_grade k B a c h.ne
    by_cases hr : a.1.val ≤ c.val 0
    · have hb := mixedError_weight k B C' a c hr
      have he := mixed_exp_grade a
      have hc : Finsupp.weight mixedWeights (rowExponent (rowPair false a).1 (rowPair false a).2) <
          mixedColGrade c-3*a.1.val+1 := by omega
      have hz := hb _ hc
      rw [coeff_sub,sub_eq_zero] at hz
      exact hz.trans h0
    · unfold modelBaseMatrix readPoly
      rw [modelRestriction_expansion,Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hr),
        Nat.cast_zero,map_zero,zero_mul,coeff_zero]
  · intro a c h
    exact mixedBase_exact_grade k B a c h.ne
  · intro a c he
    by_cases hr : a.1.val ≤ c.val 0
    · have h := mixedError_weight k B C' a c hr
      have hw := mixed_exp_grade a
      have hx : Finsupp.weight mixedWeights (rowExponent (rowPair false a).1 (rowPair false a).2) =
           mixedColGrade c-3*a.1.val := by omega
      exact weightAtLeast_coeff_eq h hx
    · unfold modelBaseMatrix readPoly
      rw [modelRestriction_expansion,modelRestriction_expansion,
        Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hr),Nat.cast_zero,map_zero,zero_mul,zero_mul]

theorem mixed_base_det_abs (k : ℕ) (B C' : ℝ) (hB : B ≠ 0) :
    |atlasDet (coefficientGauge k) (modelBaseMatrix k false 0 B C')| =
      factorialFactor k * |B| ^ tau k := by
  rw [mixed_base_det_eq k B C' hB,grid_base_det_abs]

theorem affine_model_weighted_det (k : ℕ) (n : Orders k) (hn : 1 ≤ n.val)
    (A B C' κ ell r₀ : ℝ) (e : Tangent) (φ : ℕ → ℝ) (hA : A ≠ 0) :
    |atlasDet (coefficientGauge k) (modelMovingMatrix k n true A B C' κ ell r₀ e φ)| =
      (∏ a : Rows k, |if a.1.val = n.val then -κ⁻¹ else 1|) * factorialFactor k * |A| ^ tau k := by
  have hb := base_det_ne_zero k true A B C' hA
  rw [linearModel_det_transfer k n hn true A B C' κ ell r₀ e φ hb,abs_mul,Finset.abs_prod,
    weighted_base_det_abs,mul_assoc]

theorem affine_model_mixed_det (k : ℕ) (n : Orders k) (hn : 1 ≤ n.val)
    (B C' κ ell r₀ : ℝ) (e : Tangent) (φ : ℕ → ℝ) (hB : B ≠ 0) :
    |atlasDet (coefficientGauge k) (modelMovingMatrix k n false 0 B C' κ ell r₀ e φ)| =
      (∏ a : Rows k, |if a.1.val = n.val then -κ⁻¹ else 1|) * factorialFactor k * |B| ^ tau k := by
  have hb := base_det_ne_zero k false 0 B 0 hB
  change atlasDet (coefficientGauge k) (modelBaseMatrix k false 0 B 0) ≠ 0 at hb
  rw [← mixed_base_det_eq k B C' hB] at hb
  rw [linearModel_det_transfer k n hn false 0 B C' κ ell r₀ e φ hb,abs_mul,Finset.abs_prod,
    mixed_base_det_abs k B C' hB,mul_assoc]

end PaperI.GaussAtlas
