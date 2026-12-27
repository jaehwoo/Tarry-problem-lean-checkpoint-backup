import HECheckRows

/-! The exact matching of the grade multiplicities in II1470 and II1477.
For cases without a grade condition only the constant weight is used. -/
namespace PaperII.Finite78
open PaperI

def requiredGrade {k : ℕ} (i : ℕ) (α : MonomialIndex k) : ℕ := match i with
  | 1 | 6 => totalDegree α.val
  | 10 | 11 => (α.val 0).val + (α.val 1).val
  | 12 | 13 => (α.val 1).val
  | 15 => (α.val 2).val
  | 17 | 18 => (α.val 0).val + (α.val 2).val
  | _ => 0

theorem grade_le {k : ℕ} (i : ℕ) (α : MonomialIndex k) : requiredGrade i α ≤ k := by
  have hd := α.property.2
  rw [totalDegree, Fin.sum_univ_three] at hd
  unfold requiredGrade
  split <;> first | exact α.property.2 | omega

def multiplicity {k : ℕ} (i : ℕ) (f : Fin (size78 k) → MonomialIndex k) (d : ℕ) : ℕ :=
  (Finset.univ.filter fun j => requiredGrade i (f j) = d).card

private theorem finite_multiplicities (k : ℕ) (hk : k = 7 ∨ k = 8) :
    ∀ a : Fin 22, ∀ d : Fin (k+1),
      multiplicity (a.val+1) (fun j => (literalRows k (a.val+1) j).2) d.val =
      multiplicity (a.val+1) (inputIndex k) d.val := by
  rcases hk with rfl | rfl <;> decide +kernel

theorem grading_multiplicities (k i : ℕ) (hk : k = 7 ∨ k = 8) (hi : 1 ≤ i ∧ i ≤ 22)
    (d : ℕ) :
    multiplicity i (fun j => (literalRows k i j).2) d = multiplicity i (inputIndex k) d := by
  by_cases hd : d ≤ k
  · have ha := finite_multiplicities k hk ⟨i-1, by omega⟩ ⟨d,by omega⟩
    dsimp only at ha
    rw [Nat.sub_add_cancel hi.1] at ha
    exact ha
  · have hz (f : Fin (size78 k) → MonomialIndex k) : multiplicity i f d = 0 := by
      have hn (j : Fin (size78 k)) : requiredGrade i (f j) ≠ d :=
        ne_of_lt (lt_of_le_of_lt (grade_le _ _) (lt_of_not_ge hd))
      simp [multiplicity,hn]
    rw [hz, hz]

theorem row_certificate (k i : ℕ) (hk : k = 7 ∨ k = 8) (hi : 1 ≤ i ∧ i ≤ 22) :
    Function.Bijective (inputIndex k) ∧ Function.Injective (literalRows k i) ∧
    (∀ j, (literalRows k i j).1 < samples i) ∧
    (∀ t : Fin (samples i), ∃ j, (literalRows k i j).1 = t.val) ∧
    ((fun a : Fin 3 => ∑ j, (((literalRows k i j).2).val a).val) = sums k i) ∧
    (∀ d, multiplicity i (fun j => (literalRows k i j).2) d = multiplicity i (inputIndex k) d) :=
  ⟨inputIndex_bijective k hk,literalRows_injective k i hk hi,sample_lt k i hk hi,
    sample_used k i hk hi,rowExponentSums k i hk hi,grading_multiplicities k i hk hi⟩

#print axioms grade_le
#print axioms finite_multiplicities
#print axioms grading_multiplicities
#print axioms row_certificate
end PaperII.Finite78
