import PaperILean.QRepresentation
import PaperILean.TotalDegreeTransfer
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.BigOperators

/-! Polynomial-time pullback for the literal homogenized affine Q flow. -/
noncomputable section
open scoped BigOperators
namespace PaperI.QSamplingFlow
open QRepresentation

abbrev RealPoly := QRepresentation.Poly ℝ
abbrev TimePoly := Polynomial RealPoly

private def timeTerm (r : ℕ) (i : Fin 4) (c : ℝ) : TimePoly :=
  Polynomial.monomial r (MvPolynomial.C c * MvPolynomial.X i)

/-- The four coordinates of the literal flow, with the fourth left homogeneous. -/
def timeCoordinate : Fin 4 → TimePoly := ![
    timeTerm 0 0 1 + timeTerm 1 1 1 + timeTerm 2 2 (1/2) + timeTerm 3 3 (1/6),
    timeTerm 0 1 1 + timeTerm 1 2 1 + timeTerm 2 3 (1/2),
    timeTerm 0 2 1 + timeTerm 1 3 1,
    timeTerm 0 3 1]

/-- Pullback of multivariate polynomials to polynomials in the time variable. -/
def timePullback : RealPoly →ₐ[ℝ] TimePoly := MvPolynomial.aeval timeCoordinate

private theorem derivative_timeTerm (r : ℕ) (i : Fin 4) (c : ℝ) :
    (timeTerm (r+1) i c).derivative = timeTerm r i ((r+1 : ℝ) * c) := by
  rw [timeTerm, Polynomial.derivative_monomial_succ, timeTerm, MvPolynomial.C_mul]
  congr 1
  have hc : MvPolynomial.C ((r : ℝ) + 1) = ((r : RealPoly) + 1) := by simp
  rw [hc]
  ring

private theorem derivative_timeTerm_zero (i : Fin 4) (c : ℝ) :
    (timeTerm 0 i c).derivative = 0 := by simp [timeTerm]

private theorem derivative_timeCoordinate (i : Fin 4) :
    (timeCoordinate i).derivative = timePullback (N ℝ (MvPolynomial.X i)) := by
  fin_cases i
  · change (_ + _ + _ + _ : TimePoly).derivative = timePullback (N ℝ (MvPolynomial.X 0))
    rw [N_X0, timePullback, MvPolynomial.aeval_X]
    change (_ + _ + _ + _ : TimePoly).derivative = _ + _ + _
    norm_num [Polynomial.derivative_add, derivative_timeTerm_zero, derivative_timeTerm]
  · change (_ + _ + _ : TimePoly).derivative = timePullback (N ℝ (MvPolynomial.X 1))
    rw [N_X1, timePullback, MvPolynomial.aeval_X]
    change (_ + _ + _ : TimePoly).derivative = _ + _
    norm_num [Polynomial.derivative_add, derivative_timeTerm_zero, derivative_timeTerm]
  · change (_ + _ : TimePoly).derivative = timePullback (N ℝ (MvPolynomial.X 2))
    rw [N_X2, timePullback, MvPolynomial.aeval_X]
    change (_ + _ : TimePoly).derivative = timeTerm 0 3 1
    norm_num [Polynomial.derivative_add, derivative_timeTerm_zero, derivative_timeTerm]
  · change (timeTerm 0 3 1).derivative = timePullback (N ℝ (MvPolynomial.X 3))
    simp [N_X3, derivative_timeTerm_zero]

/-- Differentiation in the time variable acts through the actual generator. -/
theorem derivative_timePullback (p : RealPoly) :
    (timePullback p).derivative = timePullback (N ℝ p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h : N ℝ (MvPolynomial.C a) = 0 := (N ℝ).map_algebraMap a
    rw [h, map_zero]
    simp [timePullback, MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
  | add p q hp hq =>
    rw [map_add, Polynomial.derivative_add, hp, hq, Derivation.map_add, map_add]
  | mul_X p i ih =>
    rw [map_mul, Polynomial.derivative_mul, ih, Derivation.leibniz, map_add]
    simp only [smul_eq_mul, map_mul]
    have h : timePullback (MvPolynomial.X i) = timeCoordinate i := MvPolynomial.aeval_X _ _
    rw [h, derivative_timeCoordinate]
    ring

/-- Literal homogeneous Q substitution at a real time. -/
def homogeneousPullback (t : ℝ) : RealPoly →ₐ[ℝ] RealPoly :=
  MvPolynomial.aeval (fun i => (timeCoordinate i).eval (MvPolynomial.C t))

@[simp] theorem homogeneousPullback_X_last (t : ℝ) :
    homogeneousPullback t (MvPolynomial.X (Fin.last 3)) = MvPolynomial.X (Fin.last 3) := by
  simp [homogeneousPullback, timeCoordinate, timeTerm, Polynomial.eval_monomial, Fin.last]

private def timeEvalHom (t : ℝ) : TimePoly →ₐ[ℝ] RealPoly where
  toRingHom := Polynomial.evalRingHom (MvPolynomial.C t)
  commutes' r := by simp [Polynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]

@[simp] theorem eval_timePullback (t : ℝ) (p : RealPoly) :
    (timePullback p).eval (MvPolynomial.C t) = homogeneousPullback t p := by
  change (timeEvalHom t).comp timePullback p = _
  rw [timePullback, MvPolynomial.comp_aeval]
  rfl

@[simp] theorem homogeneousPullback_zero (p : RealPoly) : homogeneousPullback 0 p = p := by
  have he : homogeneousPullback 0 = AlgHom.id ℝ RealPoly := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [homogeneousPullback, MvPolynomial.aeval_X, AlgHom.id_apply]
    fin_cases i <;> simp [timeCoordinate, timeTerm, Polynomial.eval_monomial]
  exact congrArg (fun f : RealPoly →ₐ[ℝ] RealPoly => f p) he

private theorem isHomogeneous_eval_timeTerm (t c : ℝ) (r : ℕ) (i : Fin 4) :
    ((timeTerm r i c).eval (MvPolynomial.C t)).IsHomogeneous 1 := by
  rw [timeTerm, Polynomial.eval_monomial, ← map_pow]
  exact (MvPolynomial.isHomogeneous_C_mul_X c i).mul (MvPolynomial.isHomogeneous_C _ _)

private theorem isHomogeneous_eval_timeCoordinate (t : ℝ) (i : Fin 4) :
    ((timeCoordinate i).eval (MvPolynomial.C t)).IsHomogeneous 1 := by
  fin_cases i
  · change (Polynomial.eval (MvPolynomial.C t) (_ + _ + _ + _ : TimePoly)).IsHomogeneous 1
    simp only [Polynomial.eval_add]
    exact (((isHomogeneous_eval_timeTerm t _ _ _).add (isHomogeneous_eval_timeTerm t _ _ _)).add
      (isHomogeneous_eval_timeTerm t _ _ _)).add (isHomogeneous_eval_timeTerm t _ _ _)
  · change (Polynomial.eval (MvPolynomial.C t) (_ + _ + _ : TimePoly)).IsHomogeneous 1
    simp only [Polynomial.eval_add]
    exact ((isHomogeneous_eval_timeTerm t _ _ _).add (isHomogeneous_eval_timeTerm t _ _ _)).add
      (isHomogeneous_eval_timeTerm t _ _ _)
  · change (Polynomial.eval (MvPolynomial.C t) (_ + _ : TimePoly)).IsHomogeneous 1
    simp only [Polynomial.eval_add]
    exact (isHomogeneous_eval_timeTerm t _ _ _).add (isHomogeneous_eval_timeTerm t _ _ _)
  · exact isHomogeneous_eval_timeTerm t 1 0 3

/-- The homogeneous degree is preserved at every real node. -/
theorem homogeneousPullback_preserves (k : ℕ) (t : ℝ) (p : RealPoly)
    (hp : p.IsHomogeneous k) : (homogeneousPullback t p).IsHomogeneous k := by
  simpa only [homogeneousPullback, one_mul] using
    hp.aeval _ (isHomogeneous_eval_timeCoordinate t)

/-- Dehomogenization at w = 1. -/
def dehomogenize : RealPoly →ₐ[ℝ] TotalDegreeTransfer.Poly :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 1]

/-- Substituting the normalized Q coordinates after setting w = 1 agrees with
setting w = 1 after applying the homogeneous flow. -/
theorem dehomogenize_pullback (t : ℝ) (p : RealPoly) :
    dehomogenize (homogeneousPullback t p) =
      MvPolynomial.aeval (TotalDegreeTransfer.affineCoordinate t) (dehomogenize p) := by
  have he : dehomogenize.comp (homogeneousPullback t) =
      (MvPolynomial.aeval (TotalDegreeTransfer.affineCoordinate t)).comp dehomogenize := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, homogeneousPullback, MvPolynomial.aeval_X]
    fin_cases i <;>
      simp [dehomogenize, timeCoordinate, timeTerm, Polynomial.eval_monomial,
        TotalDegreeTransfer.affineCoordinate, TotalDegreeTransfer.linearCoordinate,
        TotalDegreeTransfer.offset, MvPolynomial.algebraMap_eq, div_eq_mul_inv] <;>
      simp only [← map_pow, mul_assoc, mul_left_comm, mul_comm, ← map_mul]
  exact congrArg (fun f : RealPoly →ₐ[ℝ] TotalDegreeTransfer.Poly => f p) he

/-- Coefficientwise application of a linear scalar functional to the time polynomial. -/
def functionalPolynomial (f : RealPoly →ₗ[ℝ] ℝ) (p : TimePoly) : Polynomial ℝ :=
  Polynomial.ofFinsupp (p.toFinsupp.mapRange f (map_zero f))

@[simp] theorem functionalPolynomial_coeff (f : RealPoly →ₗ[ℝ] ℝ) (p : TimePoly) (r : ℕ) :
    (functionalPolynomial f p).coeff r = f (p.coeff r) := rfl

@[simp] theorem derivative_functionalPolynomial (f : RealPoly →ₗ[ℝ] ℝ) (p : TimePoly) :
    (functionalPolynomial f p).derivative = functionalPolynomial f p.derivative := by
  ext r
  simp only [Polynomial.coeff_derivative, functionalPolynomial_coeff]
  rw [mul_comm (f _), ← smul_eq_mul, ← f.map_smul]
  congr 1
  simp [Algebra.smul_def, mul_comm]

/-- Evaluation of a scalar output commutes with taking that scalar functional. -/
theorem eval_functionalPolynomial (f : RealPoly →ₗ[ℝ] ℝ) (p : TimePoly) (t : ℝ) :
    (functionalPolynomial f p).eval t = f (p.eval (MvPolynomial.C t)) := by
  have he (p q : TimePoly) : functionalPolynomial f (p + q) =
      functionalPolynomial f p + functionalPolynomial f q := by
    ext
    simp
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [he, hp, hq]
  | monomial r a =>
    have hm : functionalPolynomial f (Polynomial.monomial r a) =
        Polynomial.monomial r (f a) := by
      ext i
      by_cases hi : r = i <;> simp [Polynomial.coeff_monomial, hi]
    rw [hm, Polynomial.eval_monomial, Polynomial.eval_monomial, ← map_pow, mul_comm a,
      ← MvPolynomial.smul_eq_C_mul, f.map_smul, smul_eq_mul, mul_comm]

/-- The `r`th derivative tracks `N^r`; at zero this identifies all Taylor coefficients. -/
theorem iterate_derivative_functional (f : RealPoly →ₗ[ℝ] ℝ) (p : RealPoly) (r : ℕ) :
    Polynomial.derivative^[r] (functionalPolynomial f (timePullback p)) =
      functionalPolynomial f (timePullback ((N ℝ)^[r] p)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      derivative_functionalPolynomial, derivative_timePullback]

/-- The exact factorial coefficient used in I1831. -/
theorem factorial_mul_functional_coeff (f : RealPoly →ₗ[ℝ] ℝ) (p : RealPoly) (r : ℕ) :
    (r.factorial : ℝ) * (functionalPolynomial f (timePullback p)).coeff r =
      f ((N ℝ)^[r] p) := by
  have h := congrArg (fun q : Polynomial ℝ => q.eval 0) (iterate_derivative_functional f p r)
  change (Polynomial.derivative^[r] (functionalPolynomial f (timePullback p))).eval 0 =
    (functionalPolynomial f (timePullback ((N ℝ)^[r] p))).eval 0 at h
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, eval_functionalPolynomial, eval_timePullback,
    homogeneousPullback_zero] at h
  simpa [nsmul_eq_mul] using h

end PaperI.QSamplingFlow
