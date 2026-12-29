import HLWord
namespace PaperII.Finite11.LU
open PaperII.Finite78.LU

/-! All 363 congruences for a column are checked by a single identity.
Each quotient is shifted by the same constant to keep it nonnegative.
Digit bounds on both sides rule out any carries. -/
theorem digit_sum {x q i : ℕ} (h : ∀ j ≤ i, digit x j + P * digit q j < B) :
    digit (x + P*q) i = digit x i + P * digit q i := by
  have step {x q : ℕ} (h : x % B + P * (q % B) < B) :
      (x + P*q) % B = x % B + P * (q % B) ∧
      (x + P*q) >>> 96 = (x >>> 96) + P * (q >>> 96) := by
    have he : x + P*q = x%B + P*(q%B) + B*(x/B + P*(q/B)) := by
      have h₁ := Nat.mod_add_div x B
      have h₂ := Nat.mod_add_div q B
      linear_combination (norm := ring) -h₁ - P*h₂
    rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
    refine ⟨rfl,?_⟩
    simp only [Nat.shiftRight_eq_div_pow, ← show B = 2^96 from rfl]
    rw [Nat.add_mul_div_left _ _ (by decide : 0 < B),Nat.div_eq_of_lt h,zero_add]
  induction i generalizing x q with
  | zero =>
    have hh := h 0 (by omega)
    simp only [digit,Nat.mul_zero,Nat.shiftRight_zero] at hh ⊢
    exact (step hh).1
  | succ i ih =>
    have hh := h 0 (by omega)
    simp only [digit,Nat.mul_zero,Nat.shiftRight_zero] at hh
    rw [digit_next, (step hh).2,digit_next x,digit_next q]
    apply ih
    intro j hj
    rw [← digit_next,← digit_next]
    exact h (j+1) (by omega)

def ones : ℕ := (B^363 - 1) / (B-1)
def bias : ℕ := 2^67 * ones
def capA : ℕ := (2^84 - 1) * ones
def capQ : ℕ := (2^68 - 1) * ones
def mask : ℕ := (2^20 - 1) * ones

theorem capacities : ∀ j : Fin 363, digit capA j.val ≤ 2^84 ∧ digit capQ j.val ≤ 2^68 ∧
    digit bias j.val ≤ 2^68 ∧ digit mask j.val ≤ C := by decide +kernel

def parallel (a b : ℕ) : Bool :=
  let q := (b + P*bias - a)/P
  (a &&& capA == a) && (q &&& capQ == q) && (a + P*q == b + P*bias)

theorem parallel_eq {a b : ℕ} (h : parallel a b = true)
    (hb : ∀ j : Fin 363, digit b j.val ≤ 2^84) (i : Fin 363) :
    (digit a i.val : ZMod P) = (digit b i.val : ZMod P) := by
  let q := (b + P*bias - a)/P
  simp only [parallel,Bool.and_eq_true,beq_iff_eq] at h
  have upper {x y : ℕ} (hx : x ≤ 2^84) (hy : y ≤ 2^68) : x + P*y < B :=
    lt_of_le_of_lt (Nat.add_le_add hx (Nat.mul_le_mul_left P hy)) (by decide)
  have hv : a + P*q = b + P*bias := h.2
  have hl := congrArg (fun x => digit x i.val) hv
  change digit (a+P*q) i.val = digit (b+P*bias) i.val at hl
  have hs (j : ℕ) (hj : j ≤ i.val) := capacities ⟨j,hj.trans_lt i.isLt⟩
  rw [digit_sum (fun j hj => upper ((digit_mask h.1.1 j).trans (hs j hj).1)
      ((digit_mask h.1.2 j).trans (hs j hj).2.1)),
    digit_sum (fun j hj => upper (hb ⟨j,hj.trans_lt i.isLt⟩) (hs j hj).2.2.1)] at hl
  have hc := congrArg (fun x : ℕ => (x : ZMod P)) hl
  simpa only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero] using hc

#print axioms digit_sum
#print axioms capacities
#print axioms parallel_eq
end PaperII.Finite11.LU
