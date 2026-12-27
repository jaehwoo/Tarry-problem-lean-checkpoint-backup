import HEWordProduct

/-! II1457 and II1470. Each column of the integer matrix agrees modulo
1000033 with the product of the indicated triangular factors, in pivot order. -/
namespace PaperII.Finite78.LU

def same : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, a, b => (a % B % P == b % B % P) && same n (a >>> 96) (b >>> 96)

theorem same_eq {n a b : ℕ} (h : same n a b = true) (i : ℕ) (hi : i < n) :
    (digit a i : ZMod P) = digit b i := by
  induction n generalizing i a b with
  | zero => omega
  | succ n ih =>
    simp only [same,Bool.and_eq_true,beq_iff_eq] at h
    cases i with
    | zero =>
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      simpa [digit,Nat.ModEq] using h.1
    | succ i =>
      rw [digit_next, digit_next]
      exact ih h.2 i (by omega)

def lowers (l j : ℕ) := l % B^j = 0
def uppers (u j : ℕ) := u < B^(j+1)

theorem lower_slot {x j i : ℕ} (h : lowers x j) (hij : i < j) : digit x i = 0 := by
  rw [digit_eq]
  have hd : B^i * B ∣ x := by
    rw [← pow_succ]
    exact dvd_trans (pow_dvd_pow B hij) (Nat.dvd_of_mod_eq_zero h)
  obtain ⟨a,rfl⟩ := hd
  rw [mul_assoc, Nat.mul_div_cancel_left _ (by exact pow_pos (by decide : 0 < B) _),Nat.mul_mod_right]

theorem upper_slot {x j i : ℕ} (h : uppers x j) (hij : j < i) : digit x i = 0 := by
  rw [digit_eq, Nat.div_eq_of_lt (show x < B^i from lt_of_lt_of_le h
    (Nat.pow_le_pow_right (by decide : 0 < B) hij)), Nat.zero_mod]

variable {n : ℕ}

def good (A L U : List ℕ) (p : Equiv.Perm (Fin n)) (m : ℕ) (j : Fin n) : Bool :=
  let l := L.getD j.val 0
  let u := U.getD j.val 0
  l % B^j.val == 0 && decide (u < B^(j.val+1)) &&
    l &&& m == l && u &&& m == u && same n (A.getD (p j).val 0) (act L u)

def reduced {n : ℕ} (A : List ℕ) : Matrix (Fin n) (Fin n) (ZMod P) :=
  fun i j => (mat A i j : ZMod P)

theorem factor {A L U : List ℕ} {p : Equiv.Perm (Fin n)} {m : ℕ} (hn : n ≤ 164)
    (hl : L.length = n) (hm : ∀ i : Fin n, digit m i.val ≤ C)
    (hg : ∀ j, good A L U p m j = true) :
    (reduced L : Matrix (Fin n) (Fin n) _).BlockTriangular OrderDual.toDual ∧
    (reduced U : Matrix (Fin n) (Fin n) _).BlockTriangular id ∧
    (reduced A).submatrix id p = reduced L * reduced U := by
  simp only [good, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hg
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    unfold reduced mat
    rw [lower_slot (hg j).1.1.1.1 (show i.val < j.val from hij),Nat.cast_zero]
  · intro i j hij
    unfold reduced mat
    rw [upper_slot (hg j).1.1.1.2 (show j.val < i.val from hij),Nat.cast_zero]
  · funext i j
    rw [Matrix.submatrix_apply, Matrix.mul_apply]
    have hb (i k : Fin n) : digit (L.getD k.val 0) i.val ≤ C :=
      (digit_mask (hg k).1.1.2 _).trans (hm i)
    have hu (k : Fin n) : digit (U.getD j.val 0) k.val ≤ C :=
      (digit_mask (hg j).1.2 _).trans (hm k)
    have h := same_eq (hg j).2 i.val i.isLt
    rw [digit_act hn hl hb hu, Nat.cast_sum] at h
    simpa only [Nat.cast_mul] using h

#print axioms same_eq
#print axioms lower_slot
#print axioms upper_slot
#print axioms factor
end PaperII.Finite78.LU
