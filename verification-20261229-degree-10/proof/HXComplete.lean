import HXCore
import HXAll

namespace PaperII.Finite10
open PaperII.Finite78 (region)

theorem complete_minor (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 22) : CompleteMinor i :=
  minor_of_residue i hi (all_det i hi)

theorem exact_complete_regular_minors :
    (∀ i, 1 ≤ i → i ≤ 22 → CompleteMinor i ∧
      IsLeast {p : ℝ | ∃ x y z, region i x y z ∧ actualExponent i x y z = p}
        (minimumTail i : ℝ) ∧ (minimumTail i = 819 ↔ i = 19)) ∧
    IsLeast {p : ℝ | ∃ i, 1 ≤ i ∧ i ≤ 22 ∧ ∃ x y z, region i x y z ∧
      actualExponent i x y z = p} 819 ∧
    region 19 0 1 0 ∧ actualExponent 19 0 1 0 = 819 := by
  refine ⟨?_,all_minima,case19.2.2.2.1,?_⟩
  · intro i hi hi'
    have hm := complete_minor i ⟨hi,hi'⟩
    exact ⟨hm,minima_of_data hi hi' rfl hm.output,(minimum_case hi hi').2⟩
  · rw [actual_eq 19 (by decide)]
    exact case19.2.2.2.2.1

#print axioms complete_minor
#print axioms exact_complete_regular_minors
end PaperII.Finite10
