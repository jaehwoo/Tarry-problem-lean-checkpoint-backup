import tail.ActualMixedGrade
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fin.VecNotation

noncomputable section
namespace PaperI.RegularActualMixed

open scoped Polynomial
open Polynomial
abbrev Physical := MvPolynomial (Fin 3) ℝ
abbrev Exp := Fin 3 →₀ ℕ
private abbrev mc := MvPolynomial.C (σ:=Fin 3) (R:=ℝ)
private abbrev x (i : Fin 3) : Physical := MvPolynomial.X i
private abbrev grade (v : Exp) := v 0 + v 1

def homogenize : Physical →+* Physical[X] := MvPolynomial.eval₂Hom (Polynomial.C.comp mc)
  ![Polynomial.C (x 0) * X, Polynomial.C (x 1) * X, Polynomial.C (x 2)]

private theorem threePowers {S : Type*} [CommMonoid S] (v : Exp) (f : Fin 3 → S) :
    v.prod (fun i n => f i ^ n) = f 0 ^ v 0 * f 1 ^ v 1 * f 2 ^ v 2 := by
  rw [Finsupp.prod_fintype v (fun i n => f i ^ n) (fun _ => pow_zero _),Fin.prod_univ_three]

private theorem homogenize_monomial (v : Exp) (c : ℝ) :
    homogenize (MvPolynomial.monomial v c) =
    Polynomial.C (MvPolynomial.monomial v c) * X^(grade v) := by
  unfold homogenize
  rw [MvPolynomial.eval₂Hom_monomial, MvPolynomial.monomial_eq]
  simp only [threePowers,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.cons_val_fin_one, RingHom.comp_apply, mul_pow, map_mul, map_pow, pow_add]
  dsimp [Matrix.vecHead,Matrix.vecTail,grade,x,mc]
  ring

theorem grade_row_readout (P : Physical) (r : Exp) :
    MvPolynomial.coeff r ((homogenize P).coeff (grade r)) = MvPolynomial.coeff r P := by
  classical
  conv_lhs => rw [P.as_sum, map_sum, Polynomial.finset_sum_coeff, MvPolynomial.coeff_sum]
  simp_rw [homogenize_monomial, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single r]
  · simp
  · intro v hv h
    split <;> simp [MvPolynomial.coeff_monomial,h]
  · intro h
    have hc := MvPolynomial.not_mem_support_iff.mp h
    simp [hc]

/-- The original sample-output entry in I1689, including all six data. -/
def sampledPolynomial (g : Fin 6 → ℝ) (v : Exp) : Physical :=
  (x 0+mc (g 0)*x 1+mc (g 1)*x 2+mc (g 2))^(v 0) *
  (x 1+mc (g 3)*x 2+mc (g 4))^(v 1) * (x 2+mc (g 5))^(v 2)

private theorem scale_x (i : Fin 3) : homogenize (x i) =
    (![Polynomial.C (x 0)*X, Polynomial.C (x 1)*X, Polynomial.C (x 2)] : Fin 3 → Physical[X]) i := by
  simp [homogenize,x]
private theorem scale_c (c : ℝ) : homogenize (mc c) = Polynomial.C (mc c) := by
  simp [homogenize,mc]

theorem original_x_y_scaling (g : Fin 6 → ℝ) (v : Exp) :
    homogenize (sampledPolynomial g v) =
    scaledMonomial (mc (g 0)) (mc (g 1)) (mc (g 2)) (mc (g 3)) (mc (g 4)) (mc (g 5))
      (x 0) (x 1) (x 2) (v 0) (v 1) (v 2) := by
  simp only [sampledPolynomial,scaledMonomial,affineLinear,map_pow,map_mul,map_add,
    scale_x,scale_c,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,
    Matrix.cons_val_fin_one]
  dsimp [Matrix.vecHead,Matrix.vecTail,grade,x,mc]
  ring


def eraseLower (g : Fin 6 → ℝ) : Fin 6 → ℝ := ![g 0,0,0,0,0,g 5]

/-- In the literal ordinary sampled coefficient matrix, matching x,y grade
multiplicities is sufficient to erase all four off-grade frame coordinates.
There is no bound on those coordinates and the rows may select different states. -/
theorem physical_selected_minor {n : Type*} [Fintype n] [DecidableEq n]
    (input output : n → Exp) (g : n → Fin 6 → ℝ)
    (matched : ∀ r, output r 0 + output r 1 = input r 0 + input r 1) :
    let A : Matrix n n ℝ := fun r c => MvPolynomial.coeff (output r) (sampledPolynomial (g r) (input c))
    let B : Matrix n n ℝ := fun r c => MvPolynomial.coeff (output r) (sampledPolynomial (eraseLower (g r)) (input c))
    A.det = B.det := by
  classical
  intro A B
  let mat (G : n → Fin 6 → ℝ) : Matrix n n ℝ := fun r v =>
    (MvPolynomial.coeffAddMonoidHom (output r))
      ((scaledMonomial (mc (G r 0)) (mc (G r 1)) (mc (G r 2)) (mc (G r 3)) (mc (G r 4))
        (mc (G r 5)) (x 0) (x 1) (x 2) (input v 0) (input v 1) (input v 2)).coeff
          (input r 0 + input r 1))
  have repr (G : n → Fin 6 → ℝ) :
      (fun r v => MvPolynomial.coeff (output r) (sampledPolynomial (G r) (input v)) : Matrix n n ℝ)
         = mat G := by
    ext r v
    change _ = MvPolynomial.coeff _ _
    rw [←original_x_y_scaling,←matched]
    exact (grade_row_readout _ _).symm
  rw [show A=mat g from repr g, show B=mat (fun r => eraseLower (g r)) from repr _]
  have h := actual_selected_minor (fun v => input v 0) (fun v => input v 1) (fun v => input v 2)
    (fun r => mc (g r 0)) (fun r => mc (g r 1)) (fun r => mc (g r 2)) (fun r => mc (g r 3))
    (fun r => mc (g r 4)) (fun r => mc (g r 5)) (x 0) (x 1) (x 2)
    (fun r => MvPolynomial.coeffAddMonoidHom (output r))
  have e0 (r : n) : eraseLower (g r) 0 = g r 0 := rfl
  have e1 (r : n) : eraseLower (g r) 1 = 0 := rfl
  have e2 (r : n) : eraseLower (g r) 2 = 0 := rfl
  have e3 (r : n) : eraseLower (g r) 3 = 0 := rfl
  have e4 (r : n) : eraseLower (g r) 4 = 0 := rfl
  have e5 (r : n) : eraseLower (g r) 5 = g r 5 := rfl
  simpa only [mat,e0,e1,e2,e3,e4,e5,map_zero] using h

#print axioms physical_selected_minor

end PaperI.RegularActualMixed
