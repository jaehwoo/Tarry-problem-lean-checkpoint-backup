import HEFast
/-! Compute each polynomial once per sample and column. -/
namespace PaperII.Finite78
open LU (B digit)
def tabulate (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | 1 => f 1
  | 2 => f 2
  | 3 => f 3
  | 4 => f 4
  | n => f n

theorem tabulate_eq (f : ℕ → ℕ) : tabulate f = f := by
  funext n
  unfold tabulate
  split <;> rfl

def verifyColumns (k i : ℕ) (A : List ℕ) (j : ℕ) : Bool :=
  allLt (fun r =>
    let e := rawRow k i r
    digit (A.getD j 0) r ==
      digit (tabulate (fun t => packed (coords (model i) t) (rawInput k j)) e.1)
        (slot (rawInput k e.2))) (size78 k)

theorem allLt_iff (p : ℕ → Bool) (n : ℕ) :
    allLt p n = true ↔ ∀ j, j < n → p j = true := by
  induction n with
  | zero => simp [allLt]
  | succ n ih =>
    rw [allLt,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨hp,hq⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h|rfl
      · exact hq j h
      · exact hp
    · exact fun h => ⟨h n (by omega),fun j hj => h j (by omega)⟩

def part (k i : ℕ) (A : List ℕ) (start len : ℕ) : Bool :=
  allLt (fun j => verifyColumns k i A (j+start)) len

theorem join_parts {k i : ℕ} {A : List ℕ} {n m : ℕ}
    (h : part k i A 0 n = true) (g : part k i A n m = true) :
    part k i A 0 (n + m) = true := by
  simp only [part,allLt_iff,add_zero] at h g ⊢
  intro j hj
  by_cases h' : j < n
  · exact h _ h'
  · simpa [Nat.sub_add_cancel (le_of_not_gt h')] using g (j-n) (by omega)

theorem of_parts {k i : ℕ} {A : List ℕ}
    (h : part k i A 0 (size78 k) = true) : checkMatrix k i A = true := by
  simpa only [part,verifyColumns,tabulate_eq,checkMatrix,checkColumn,add_zero] using h

#print axioms tabulate_eq
#print axioms allLt_iff
#print axioms join_parts
#print axioms of_parts
end PaperII.Finite78

