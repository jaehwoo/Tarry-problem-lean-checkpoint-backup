import HEAll
import HEMinor

/-! Paper II, proposition low:78:h3r:exact-certificates.
The minima are for the actual exponent sums on the designated row lists.
The case with lowest exponent is identified separately from its witnesses. -/
namespace PaperII.Finite78

theorem complete_minor (k i : ℕ) (hk : k = 7 ∨ k = 8) (hi : 1 ≤ i ∧ i ≤ 22) :
    CompleteMinor k i :=
  minor_of_residue k i hk hi (all_det k i hk hi)

theorem exact_complete_regular_minors (k : ℕ) (hk : k = 7 ∨ k = 8) :
    (∀ i, 1 ≤ i → i ≤ 22 → CompleteMinor k i ∧
      IsLeast {p : ℝ | ∃ x y z, region i x y z ∧ actualExponent k i x y z = p}
        (minimumTail k i : ℝ) ∧
      (minimumTail k i = sharpFloor k ↔ i = 19)) ∧
    IsLeast {p : ℝ | ∃ i, 1 ≤ i ∧ i ≤ 22 ∧ ∃ x y z, region i x y z ∧
      actualExponent k i x y z = p} (if k = 7 then 243 else 382) ∧
    region 19 0 1 0 ∧ actualExponent k 19 0 1 0 = (if k = 7 then 243 else 382 : ℝ) := by
  have he : (sharpFloor k : ℝ) = if k = 7 then 243 else 382 := by
    rcases hk with rfl | rfl <;> norm_num [sharpFloor]
  rw [← he]
  refine ⟨?_,all_minima k hk,(first_large_endpoint hk).1,?_⟩
  · intro i hi hi'
    have hm := complete_minor k i hk ⟨hi,hi'⟩
    exact ⟨hm,minima_of_data hk hi hi' rfl hm.output,(minimum_case hk hi hi').2⟩
  · rw [actual_eq k 19 hk (by decide)]
    exact (first_large_endpoint hk).2.1

#print axioms complete_minor
#print axioms exact_complete_regular_minors
end PaperII.Finite78

