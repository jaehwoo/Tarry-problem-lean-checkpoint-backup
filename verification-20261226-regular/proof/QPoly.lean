import QChart
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval

/-! Denominator and degree bookkeeping in the actual six real chart variables. -/
noncomputable section
namespace PaperII.Chart
open MvPolynomial
abbrev Arg := Fin 6 → ℝ
def den (v : Arg) : ℝ := D (v 3) (v 4) (v 5)

theorem den_pos (v : Arg) : 0 < den v := posD _ _ _

def Bound (j n : ℕ) (f : Arg → ℝ) : Prop :=
  ∃ p : MvPolynomial (Fin 6) ℝ, p.totalDegree ≤ n ∧ ∀ v : Arg, eval v p = den v ^ j * f v

namespace Bound
variable {j k n m : ℕ} {f g : Arg → ℝ}

theorem widen (hf : Bound j n f) (h : n ≤ m) : Bound j m f := by
  obtain ⟨p,hp,e⟩ := hf
  exact ⟨p,hp.trans h,e⟩

theorem const (c : ℝ) : Bound 0 n (fun _ => c) :=
  ⟨C c, by simp, by simp⟩

theorem var (i : Fin 6) : Bound 0 1 (fun v => v i) :=
  ⟨X i, by simp, by simp⟩

theorem add (hf : Bound j n f) (hg : Bound j n g) : Bound j n (fun v => f v + g v) := by
  obtain ⟨p,hp,e⟩ := hf
  obtain ⟨q,hq,d⟩ := hg
  exact ⟨p+q,(totalDegree_add p q).trans (max_le hp hq),by simp [e,d,mul_add]⟩

theorem mul (hf : Bound j n f) (hg : Bound k m g) :
    Bound (j+k) (n+m) (fun v => f v * g v) := by
  obtain ⟨p,hp,e⟩ := hf
  obtain ⟨q,hq,d⟩ := hg
  refine ⟨p*q,(totalDegree_mul p q).trans (Nat.add_le_add hp hq),fun v => ?_⟩
  rw [map_mul,e,d,pow_add,mul_mul_mul_comm]

theorem scale (c : ℝ) (hf : Bound j n f) : Bound j n (fun v => c * f v) := by
  simpa only [zero_add] using (const (n := 0) c).mul hf

theorem right (hf : Bound j n f) (c : ℝ) : Bound j n (fun v => f v * c) :=
  hf.mul (const (n := 0) c)

theorem div (hf : Bound j n f) (c : ℝ) : Bound j n (fun v => f v / c) := by
  simpa only [div_eq_mul_inv] using hf.right c⁻¹

theorem sub (hf : Bound j n f) (hg : Bound j n g) : Bound j n (fun v => f v - g v) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem sum {ι : Type} [Fintype ι] {a : Arg → ι → ℝ}
    (ha : ∀ i, Bound j n (fun v => a v i)) : Bound j n (fun v => ∑ i, a v i) := by
  classical
  suffices H : ∀ s : Finset ι, Bound j n (fun v => ∑ i ∈ s, a v i) from H _
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (ha i).add ih

theorem denom : Bound 0 2 den :=
  (((const 1).add ((var 3).mul (var 3))).add ((var 4).mul (var 4))).add ((var 5).mul (var 5))

theorem pad (hf : Bound j n f) : Bound (j+1) (n+2) f := by
  obtain ⟨p,hp,e⟩ := hf.mul denom
  refine ⟨p,hp,fun v => ?_⟩
  rw [e,pow_succ,mul_assoc,mul_comm (den v)]
  rfl

theorem clearOne (hf : Bound 0 n f) :
    Bound 1 n (fun v => (den v)⁻¹ * f v) := by
  obtain ⟨p,hp,e⟩ := hf
  refine ⟨p,hp,fun v => ?_⟩
  rw [e,pow_zero,one_mul,pow_one,mul_inv_cancel_left₀ (den_pos v).ne']

end Bound
#print axioms Bound.pad
#print axioms Bound.clearOne
