import YSField

/-! I1660. The reference systems use a=1 (Q) or a=0 (R).
The coefficients are homogeneous rows with the right action. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
namespace PaperII.YChart.Swap

def model (a t : ℝ) (x : Row) : Row :=
  ![x 0, x 1+t*a*x 0, x 2+t*x 1+t^2/2*a*x 0,
    x 3+t*x 2+t^2/2*x 1+(t^3/6*a+t*(1-a))*x 0]

theorem inverse (a t : ℝ) (x : Row) : model a t (model a (-t) x) = x := by
  ext i
  fin_cases i <;> simp [model] <;> ring

theorem additive (a t : ℝ) (x y : Row) :
    model a t x - model a t y = model a t (x-y) := by
  ext i
  fin_cases i <;> simp [model] <;> ring

@[simp] theorem at_zero (a : ℝ) (x : Row) : model a 0 x = x := by
  ext i
  fin_cases i <;> simp [model]

theorem comparison_deriv {g : ℝ → Row} {p q u d f y t : ℝ} {I : Set ℝ}
    (a : ℝ) (h : HasDerivWithinAt g (field p q u d f y (g t)) I t) :
    HasDerivWithinAt (fun s => model a (-s) (g s))
      (model a (-t) (field p (q-a) u (d-1) (f-1) (y-(1-a)) (g t))) I t := by
  apply hasDerivWithinAt_pi.mpr
  intro i
  have dt := ((hasDerivAt_id' t).neg).hasDerivWithinAt (s:=I)
  have x := hasDerivWithinAt_pi.mp h
  have d1 := (x 1).add ((dt.mul_const a).mul (x 0))
  have d2 := ((x 2).add (dt.mul (x 1))).add
    ((((dt.pow 2).div_const 2).mul_const a).mul (x 0))
  have d3 := (((x 3).add (dt.mul (x 2))).add
    (((dt.pow 2).div_const 2).mul (x 1))).add
    (((((dt.pow 3).div_const 6).mul_const a).add (dt.mul_const (1-a))).mul (x 0))
  fin_cases i
  · exact x 0
  · convert d1 using 1
    simp [field,model]
    ring
  · convert d2 using 1
    simp [field,model]
    ring
  · convert d3 using 1
    simp [field,model]
    ring

#print axioms inverse
#print axioms additive
#print axioms at_zero
#print axioms comparison_deriv
end PaperII.YChart.Swap

