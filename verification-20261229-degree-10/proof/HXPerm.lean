import HNSign

/-! A packed permutation with ten bits per image. A left fold over the
supplied transpositions swaps positions, precomposing the permutation
already stored. This agrees with right-to-left action on each argument. -/
namespace PaperII.PackedPerm
open PaperII.Finite9.Signed (acts)
variable {n : ℕ}

def digit (x : ℕ) (i : Fin n) : ℕ := (x >>> (10*i.val)) % 1024

def step (x : ℕ) (z : Fin n × Fin n) : ℕ :=
  let d := digit x z.1 ^^^ digit x z.2
  (x ^^^ (d <<< (10*z.1.val))) ^^^ (d <<< (10*z.2.val))

theorem digit_xor (x y : ℕ) (i : Fin n) :
    digit (x ^^^ y) i = digit x i ^^^ digit y i := by
  unfold digit
  rw [show 1024 = 2^10 by decide,Nat.shiftRight_eq_div_pow,Nat.xor_div_two_pow,
    Nat.xor_mod_two_pow,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]

theorem digit_lt (x : ℕ) (i : Fin n) : digit x i < 2^10 :=
  Nat.mod_lt _ (by decide : 0 < 1024)

theorem digit_push {d : ℕ} (hd : d < 2^10) (a i : Fin n) :
    digit (d <<< (10*a.val)) i = if i = a then d else 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  unfold digit
  rw [show 1024 = 2^10 by decide,Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight,Nat.testBit_shiftLeft]
  by_cases ha : i = a
  · subst a
    by_cases hk : k < 10
    · simp [hk]
    · have hdk : d < 2^k := hd.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      simp [hk,Nat.testBit_lt_two_pow hdk]
  rw [if_neg ha]
  by_cases hk : k < 10
  · by_cases hi : 10*i.val + k ≥ 10*a.val
    · have hdk : d < 2^(10*i.val + k - 10*a.val) :=
        hd.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_lt_two_pow hdk]
    · simp [hi]
  · simp [hk]

theorem digit_step (x : ℕ) (a b i : Fin n) :
    digit (step x (a,b)) i = digit x (if i = a then b else if i = b then a else i) := by
  have hd := Nat.xor_lt_two_pow (digit_lt x a) (digit_lt x b)
  dsimp only [step]
  rw [digit_xor,digit_xor,digit_push hd,digit_push hd]
  by_cases ha : i = a
  · subst i
    by_cases hb : a = b
    · subst b
      simp
    · simp [hb,← Nat.xor_assoc]
  by_cases hb : i = b
  · subst i
    simp [ha,Nat.xor_comm (digit x a) (digit x b),← Nat.xor_assoc]
  · simp [ha,hb]

theorem digit_fold (l : List (Fin n × Fin n)) (x : ℕ) (i : Fin n) :
    digit (l.foldl step x) i = digit x (acts l i) := by
  induction l generalizing x with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨a,b⟩ := z
    rw [List.foldl_cons,ih,digit_step]
    rfl

theorem verify (l : List (Fin n × Fin n)) (p : Fin n → Fin n) (x y : ℕ)
    (hx : ∀ i : Fin n, digit x i = i.val)
    (hy : ∀ i : Fin n, digit y i = (p i).val)
    (hf : l.foldl step x = y) : ∀ i : Fin n, acts l i = p i := by
  intro i
  apply Fin.ext
  rw [← hx,← digit_fold,hf,hy]

#print axioms digit_step
#print axioms digit_fold
#print axioms verify
end PaperII.PackedPerm
#print axioms PaperII.PackedPerm.digit_xor
#print axioms PaperII.PackedPerm.digit_lt
#print axioms PaperII.PackedPerm.digit_push
