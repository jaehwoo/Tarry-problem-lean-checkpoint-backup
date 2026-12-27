import HEWord

/-! II1457. Exact multiplication by a packed lower-triangular factor.
No carry can move between the 96-bit positions when n ≤ 164 and each
factor entry is at most 2^20. -/
namespace PaperII.Finite78.LU

def C : ℕ := 2^20

def act : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x::xs, u => x * (u % B) + act xs (u >>> 96)

theorem digit_next (x j : ℕ) : digit x (j+1) = digit (x >>> 96) j := by
  unfold digit
  rw [show 96 * (j+1) = 96 + 96*j by omega, Nat.shiftRight_add]

theorem digit_eq (x j : ℕ) : digit x j = x / B^j % B := by
  unfold digit B
  rw [Nat.shiftRight_eq_div_pow, ← pow_mul]

theorem digit_mask {m x : ℕ} (h : x &&& m = x) (i : ℕ) : digit x i ≤ digit m i := by
  conv_lhs => rw [← h]
  unfold digit B
  rw [Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]
  exact Nat.and_le_right

theorem act_eq {n : ℕ} (l : List ℕ) (h : l.length = n) (u : ℕ) :
    act l u = ∑ i : Fin n, l.getD i.val 0 * digit u i.val := by
  induction l generalizing n u with
  | nil => subst n; simp [act]
  | cons x l ih =>
    subst n
    rw [List.length_cons,act,Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ, digit_next]
    rw [ih rfl]
    simp [digit]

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

private theorem charge {n : ℕ} (hn : n ≤ 164) (f : Fin n → ℕ) (u : Fin n → ℕ)
    (x : ℕ) (hf : ∀ i, f i ≤ (1+C)*x) (hu : ∀ i, u i ≤ C) (hx : 0 < x) :
    ∑ i, f i * u i < B*x := by
  calc
    _ ≤ n * ((1+C)*x*C) := by
      simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => f i * u i) ((1+C)*x*C)
        (fun i _ => Nat.mul_le_mul (hf i) (hu i))
    _ ≤ 164 * ((1+C)*x*C) := Nat.mul_le_mul_right _ hn
    _ = 164 * ((1+C)*C)*x := by ring
    _ < B*x := Nat.mul_lt_mul_of_pos_right (by decide) hx

theorem digit_act {n : ℕ} {l : List ℕ} {u : ℕ} (hn : n ≤ 164) (hl : l.length = n)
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

#print axioms digit_next
#print axioms digit_eq
#print axioms digit_mask
#print axioms act_eq
#print axioms upos
#print axioms split
#print axioms charge
#print axioms digit_act
end PaperII.Finite78.LU
