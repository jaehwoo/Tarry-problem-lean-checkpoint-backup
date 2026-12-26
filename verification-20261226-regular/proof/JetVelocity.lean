import Differential
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
namespace PaperII.Regular
open Finset

/-- First-order data in relative coordinates at the current frame. -/
structure ShiftVelocity (z : ℝ → Shift) (w : Shift) : Prop where
  base : z 0 = 0
  linear : ∀ a i, HasDerivAt (fun t => (z t).2 a i) (w.2 a i) 0
  trans : ∀ b, HasDerivAt (fun t => (z t).1 b) (w.1 b) 0

variable {z : ℝ → Shift} {w : Shift}

theorem ShiftVelocity.contract (hz : ShiftVelocity z w) (i : I) (p : I → ℝ → ℝ)
    (v : I → ℝ) (hp : ∀ a, HasDerivAt (p a) (v a) 0) :
    HasDerivAt (fun t => ∑ a, mat (z t) a i * p a t)
      (v i + ∑ a, p a 0 * w.2 a i) 0 := by
  have he (a : I) : HasDerivAt (fun t => mat (z t) a i * p a t)
      (w.2 a i * p a 0 + mat (z 0) a i * v a) 0 :=
    ((hz.linear a i).const_add (if a = i then (1 : ℝ) else 0)).mul (hp a)
  have H := HasDerivAt.sum (u := univ) (fun a _ => he a)
  simp only [sum_add_distrib, mat, hz.base, Prod.snd_zero, Pi.zero_apply, add_zero,
    ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true] at H
  simpa only [mat, add_comm, mul_comm] using H

theorem ShiftVelocity.contract_trans (hz : ShiftVelocity z w) (k : I → ℝ) :
    HasDerivAt (fun t => ∑ b, k b * (z t).1 b) (∑ b, k b * w.1 b) 0 :=
  HasDerivAt.sum fun b _ => (hz.trans b).const_mul (k b)

theorem ShiftVelocity.second_order (hz : ShiftVelocity z w) (k : I → I → ℝ) :
    HasDerivAt (fun t => ∑ b, ∑ c, k b c * (z t).1 b * (z t).1 c) 0 0 := by
  have he (b c : I) : HasDerivAt (fun t => k b c * (z t).1 b * (z t).1 c) 0 0 := by
    simpa [hz.base] using ((hz.trans b).const_mul (k b c)).mul (hz.trans c)
  simpa using HasDerivAt.sum (u := univ) (fun b _ =>
    HasDerivAt.sum (u := univ) (fun c _ => he b c))

theorem ShiftVelocity.pullL_derivative (hz : ShiftVelocity z w) (F : Jet) (i : I) :
    HasDerivAt (fun t => pullL F (z t) i) (diffL F w i) 0 := by
  have he (a : I) := ((hz.contract_trans (fun b => F.2.1 (a,b))).const_add (F.1 a)).add
    ((hz.second_order (fun b c => F.2.2 (a,b,c))).div_const 2)
  simpa [pullL, diffL, hz.base, sum_add_distrib] using hz.contract i _ _ he

theorem ShiftVelocity.pullQ_derivative (hz : ShiftVelocity z w) (F : Jet) (i j : I) :
    HasDerivAt (fun t => pullQ F (z t) (i,j)) (diffQ F w (i,j)) 0 := by
  have he (a b : I) := (hz.contract_trans (fun c => F.2.2 (a,b,c))).const_add (F.2.1 (a,b))
  have H := hz.contract i _ _ (fun a => hz.contract j _ _ (he a))
  simpa [pullQ, diffQ, hz.base, mat, ite_mul, sum_add_distrib, add_right_comm] using H

theorem ShiftVelocity.contract_pair (hz : ShiftVelocity z w) (g : I → I → ℝ) (j k : I) :
    HasDerivAt (fun t => ∑ b, mat (z t) b j * ∑ c, mat (z t) c k * g b c)
      ((∑ c, g j c * w.2 c k) + ∑ b, g b k * w.2 b j) 0 := by
  have he (b c : I) := hasDerivAt_const (0 : ℝ) (g b c)
  have H := hz.contract j _ _ (fun b => hz.contract k _ _ (he b))
  simpa [hz.base, mat, ite_mul] using H

theorem ShiftVelocity.pullC_derivative (hz : ShiftVelocity z w) (F : Jet) (i j k : I) :
    HasDerivAt (fun t => pullC F (z t) (i,j,k)) (diffC F w (i,j,k)) 0 := by
  have H := hz.contract i _ _
    (fun a => hz.contract_pair (fun b c => F.2.2 (a,b,c)) j k)
  have perm (a b c : ℝ) : a + b + c = c + b + a := by ring
  rw [perm] at H
  simpa [pullC, diffC, hz.base, mat, ite_mul, sum_add_distrib] using H

theorem tensor_derivative {α : Type} [Fintype α] {f : ℝ → EuclideanSpace ℝ α}
    {g : EuclideanSpace ℝ α} (h : ∀ i, HasDerivAt (fun t => f t i) (g i) 0) :
    HasDerivAt f g 0 := by
  have h' : HasDerivAt (fun t i => f t i) (fun i => g i) 0 := hasDerivAt_pi.mpr h
  exact (PiLp.hasFDerivAt_equiv_symm (𝕜 := ℝ) (E := fun _ : α => ℝ) 2 _).comp_hasDerivAt 0 h'

/-- This differentiates the full Taylor pullback, before choosing physical rows. -/
theorem ShiftVelocity.pull_derivative (hz : ShiftVelocity z w) (F : Jet) :
    HasDerivAt (fun t => pull F (z t)) (D F w) 0 := by
  have hl : HasDerivAt (fun t => pullL F (z t)) (diffL F w) 0 :=
    tensor_derivative (hz.pullL_derivative F)
  have hq : HasDerivAt (fun t => pullQ F (z t)) (diffQ F w) 0 :=
    tensor_derivative (fun ij => hz.pullQ_derivative F ij.1 ij.2)
  have hc : HasDerivAt (fun t => pullC F (z t)) (diffC F w) 0 :=
    tensor_derivative (fun ijk => hz.pullC_derivative F ijk.1 ijk.2.1 ijk.2.2)
  exact hl.prodMk (hq.prodMk hc)

#print axioms ShiftVelocity.pull_derivative
