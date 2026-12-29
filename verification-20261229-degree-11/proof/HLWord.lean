import HNSign
/-! Checked multiplication of two packed triangular factors in dimension 363.
The two factors have at most 20 bits per digit. -/
namespace PaperII.Finite11.LU
open PaperII.Finite78.LU

def short : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x::xs, u => if u == 0 then 0 else x * (u % B) + short xs (u >>> 96)

theorem short_eq (l : List ℕ) (u : ℕ) : short l u = act l u := by
  induction l generalizing u with
  | nil => rfl
  | cons x l ih =>
    rw [short,act]
    split
    · rename_i h
      have hz : act l 0 = 0 := by
        clear ih
        induction l with
        | nil => rfl
        | cons a t ht => simp [act,ht]
      simp [beq_iff_eq.mp h,hz]
    · rw [ih]

#print axioms short_eq

private theorem upos (k : ℕ) : 0 < B^k := pow_pos (by decide : 0 < B) _

/-- Splitting at the i-th digit bounds the contribution from lower
digits using only the one digit immediately below that position. -/
private theorem split (x i : ℕ) (h : ∀ j ≤ i, digit x j ≤ C) :
    ∃ r q : ℕ, B*x = r + B^(i+1)*(digit x i+B*q) ∧ r ≤ (1+C)*B^i := by
  refine ⟨B*(x % B^i), x / B^i / B, ?_, ?_⟩
  · rw [digit_eq, Nat.mod_add_div, pow_succ', mul_assoc B (B^i), ← mul_add, Nat.mod_add_div]
  · cases i with
    | zero => simp [Nat.mod_one]
    | succ i =>
      rw [pow_succ, Nat.mod_mul, ← digit_eq]
      have hl := Nat.mod_lt x (upos i)
      have hr := h i (by omega)
      rw [show (1+C)*(B^i*B) = B*(B^i+B^i*C) by ring]
      exact Nat.mul_le_mul_left B (Nat.add_le_add hl.le (Nat.mul_le_mul_left (B^i) hr))

private theorem charge {n : ℕ} (hn : n ≤ 363) (f : Fin n → ℕ) (u : Fin n → ℕ)
    (x : ℕ) (hf : ∀ i, f i ≤ (1+C)*x) (hu : ∀ i, u i ≤ C) (hx : 0 < x) :
    ∑ i, f i * u i < B*x := by
  calc
    _ ≤ n * ((1+C)*x*C) := by
      simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => f i * u i) ((1+C)*x*C)
        (fun i _ => Nat.mul_le_mul (hf i) (hu i))
    _ ≤ 363 * ((1+C)*x*C) := Nat.mul_le_mul_right _ hn
    _ = 363 * ((1+C)*C)*x := by ring
    _ < B*x := Nat.mul_lt_mul_of_pos_right (by decide) hx

theorem digit_act {n : ℕ} {l : List ℕ} {u : ℕ} (hn : n ≤ 363) (hl : l.length = n)
    (hb : ∀ i j : Fin n, digit (l.getD j.val 0) i.val ≤ C)
    (hu : ∀ j : Fin n, digit u j.val ≤ C) (i : Fin n) :
    digit (act l u) i.val = ∑ j : Fin n, digit (l.getD j.val 0) i.val * digit u j.val := by
  let x := fun j : Fin n => l.getD j.val 0
  let v := fun j : Fin n => digit u j.val
  let d := fun j : Fin n => digit (x j) i.val
  have h (j : Fin n) := split (x j) i.val fun k hk => hb ⟨k,lt_of_le_of_lt hk i.isLt⟩ j
  choose r q hr hbound using h
  have hh : B * act l u = (∑ j, r j*v j) +
      B^(i.val+1)*((∑ j, d j*v j) + B*(∑ j, q j*v j)) := by
    rw [act_eq l hl]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    change B * (x j*v j) = _
    rw [← mul_assoc, hr]
    unfold d
    ring
  have hlo : ∑ j, r j*v j < B^(i.val+1) := by
    rw [pow_succ']
    exact charge hn r v _ hbound hu (upos _)
  have hhi : ∑ j, d j*v j < B := by
    have hd (j : Fin n) : d j ≤ (1+C)*1 := by
      simpa using (hb i j).trans (Nat.le_add_left C 1)
    simpa using charge hn d v 1 hd hu (by decide)
  rw [digit_eq, show act l u / B^i.val = B*act l u / B^(i.val+1) by
    rw [pow_succ', Nat.mul_div_mul_left _ _ (by decide : 0 < B)]]
  rw [hh,Nat.add_mul_div_left _ _ (upos _),Nat.div_eq_of_lt hlo,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hhi]

#print axioms upos
#print axioms split
#print axioms charge
#print axioms digit_act
end PaperII.Finite11.LU
