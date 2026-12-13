import PaperILean.GaussHTransverseJacobian
import PaperILean.NullGraphTransverseJacobian
import PaperILean.MixedJetCoefficients
import PaperILean.IndexCombinatorics

noncomputable section
namespace PaperI.OrderMSlice

open NormalFibers

inductive Chart where
  | null
  | gauss
  deriving DecidableEq

/-- Tangential exponents of the four normalization rows, in manuscript order. -/
def Chart.yOrders : Chart → Fin 4 → ℕ
  | .null => ![0, 1, 0, 0]
  | .gauss => ![0, 1, 0, 1]

def Chart.zOrders : Chart → Fin 4 → ℕ
  | .null => ![0, 0, 1, 2]
  | .gauss => ![0, 0, 1, 1]

def rowExponent (chart : Chart) (m : ℕ) (i : Fin 4) : Fin 3 →₀ ℕ :=
  Finsupp.single 2 (chart.zOrders i) + Finsupp.single 1 (chart.yOrders i) +
    Finsupp.single 0 (m - 1)

private theorem rowExponent_apply (chart : Chart) (m : ℕ) (i : Fin 4) (j : Fin 3) :
    rowExponent chart m i j = ![m - 1, chart.yOrders i, chart.zOrders i] j := by
  fin_cases j <;> simp [rowExponent, Finsupp.single_apply]

def rowIndex {k m : ℕ} (chart : Chart) (hm : 2 ≤ m) (hk : m + 1 ≤ k) :
    Fin 4 ↪ MonomialIndex k where
  toFun i := (monomialIndexEquiv k).symm ⟨rowExponent chart m i, by
    have hdeg (r : Fin 4) : chart.yOrders r + chart.zOrders r ≤ 2 := by
      cases chart <;> fin_cases r <;> decide
    simp only [nonconstantExponentSet, Set.mem_setOf_eq]
    rw [Finsupp.sum_fintype _ _ (by intro; rfl)]
    simp only [rowExponent_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
    have hi := hdeg i
    omega⟩
  inj' := by
    intro i j h
    have ha := congrArg (fun a => ((monomialIndexEquiv k) a).val) h
    have he : rowExponent chart m i = rowExponent chart m j := by
      simpa only [Equiv.apply_symm_apply] using ha
    have hy := congrFun (congrArg DFunLike.coe he) (1 : Fin 3)
    have hz := congrFun (congrArg DFunLike.coe he) (2 : Fin 3)
    simp only [rowExponent_apply, Matrix.cons_val_succ, Matrix.cons_val_zero] at hy hz
    cases chart <;> fin_cases i <;> fin_cases j <;> simp_all [Chart.yOrders, Chart.zOrders]

@[simp] theorem monomialExponent_rowIndex {k m : ℕ} (chart : Chart) (hm : 2 ≤ m)
    (hk : m + 1 ≤ k) (i : Fin 4) :
    monomialExponent (rowIndex chart hm hk i) = rowExponent chart m i := by
  change ((monomialIndexEquiv k) ((monomialIndexEquiv k).symm ⟨_, _⟩)).val = _
  rw [Equiv.apply_symm_apply]

def rawRowFactor (chart : Chart) (m : ℕ) (i : Fin 4) : ℝ :=
  (chart.zOrders i).factorial * (chart.yOrders i).factorial * ((m - 1).factorial : ℝ)

theorem rawRowFactor_pos (chart : Chart) (m : ℕ) (i : Fin 4) :
    0 < rawRowFactor chart m i := by
  unfold rawRowFactor
  positivity

theorem rawRowFactor_prod (chart : Chart) (m : ℕ) :
    ∏ i, rawRowFactor chart m i = (if chart = .null then 2 else 1) *
      ((m - 1).factorial : ℝ) ^ 4 := by
  cases chart <;> simp [rawRowFactor, Chart.yOrders, Chart.zOrders, Fin.prod_univ_succ, pow_succ] <;> ring

private theorem iterated_x_eq_repeated (n : ℕ) (P : Poly) :
    iteratedPolynomialPartial n (fun _ => 0) P = repeatedPolynomialPartial 0 n P := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih =>
      change MvPolynomial.pderiv 0 (iteratedPolynomialPartial n (fun _ => 0) P) = _
      rw [ih, polynomialPartial_repeated]
      rfl

/-- Raw rows of the original parent polynomial, after deletion of its constant. -/
def parentRows {k : ℕ} (chart : Chart) (m : ℕ) (J : CoefficientSpace k) : FrameSpace :=
  let G := originalNormalPolynomial J (m - 1)
  ![MvPolynomial.eval 0 G,
    MvPolynomial.eval 0 (MvPolynomial.pderiv 1 G),
    MvPolynomial.eval 0 (MvPolynomial.pderiv 2 G),
    MvPolynomial.eval 0 (MvPolynomial.pderiv (if chart = .null then 2 else 1)
      (MvPolynomial.pderiv 2 G))]

@[simp] theorem parentRows_gauss {k : ℕ} (m : ℕ) (J : CoefficientSpace k) :
    parentRows .gauss m J = GaussHTransverseJacobian.parentRows J m := rfl

theorem parentRows_coeff {k m : ℕ} (chart : Chart) (hm : 2 ≤ m) (hk : m + 1 ≤ k)
    (J : CoefficientSpace k) (i : Fin 4) :
    parentRows chart m J i = rawRowFactor chart m i * J (rowIndex chart hm hk i) := by
  rw [← coefficientPolynomial_coeff J (rowIndex chart hm hk i), monomialExponent_rowIndex]
  unfold parentRows originalNormalPolynomial
  rw [iterated_x_eq_repeated]
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  cases chart <;> fin_cases i <;>
    simp only [rowExponent, rawRowFactor, Chart.yOrders, Chart.zOrders,
      Matrix.cons_val_zero, Matrix.cons_val_succ, MvPolynomial.eval_zero,
      MvPolynomial.constantCoeff_eq, coeff_polynomialPartial, coeff_repeatedPolynomialPartial,
      Finsupp.zero_apply, Finsupp.single_apply, Finsupp.add_apply, h10, h20, h21, h12,
      if_true, if_false, Nat.one_ascFactorial, Finsupp.single_zero, zero_add, add_zero] <;>
    norm_num
  all_goals
    have hadd : Finsupp.single (2 : Fin 3) (1 : ℕ) + Finsupp.single 2 1 =
        Finsupp.single 2 2 := by rw [← Finsupp.single_add]
    simp [hadd, h10, h12, Nat.one_ascFactorial, add_comm, add_left_comm, add_assoc, mul_assoc]

/-- The null subgroup over the physical `(e,f)` variables. -/
def nullSubgroup (q : FrameSpace) : Fin 6 → ℝ := ![q 1, q 2, q 0, q 3, 0, 0]

private theorem null_affine_pullback (q : FrameSpace) (P : Poly) :
    affinePolynomialMap ![(nullSubgroup q) 2, (nullSubgroup q) 4,
        (nullSubgroup q) 5] (originalUpperLinearMatrix (nullSubgroup q)) P =
      pullback q 0 0 P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [affinePolynomialMap]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP =>
    rw [map_mul, hP, map_mul]
    congr 1
    fin_cases i <;>
      simp [affinePolynomialMap, affineCoordinate, originalUpperLinearMatrix,
        nullSubgroup, frameVariables, Fin.sum_univ_succ]; ring

theorem null_parentRows_action {k : ℕ} (J : CoefficientSpace k) (m : ℕ) :
    (fun q => parentRows .null m (originalUpperCoefficientPullback J (nullSubgroup q))) =
      NullGraphRawConstraints.bracketedRawNullConstraints J m := by
  funext q
  have hp : MvPolynomial.eval 0 (pullback q 0 0 (coefficientPolynomial J)) =
      phase J ![q 0, 0, 0] := by
    rw [eval_pullback_zero, eval_coefficientPolynomial]
  unfold parentRows originalNormalPolynomial NullGraphRawConstraints.bracketedRawNullConstraints
  rw [originalUpperCoefficientPullback, polynomial_affineCoefficientMap, null_affine_pullback]
  dsimp only
  rw [hp]
  rfl

end PaperI.OrderMSlice
