import HEBlocks
import HXModel
import HXRows
namespace PaperII.Finite10
open PaperI
open PaperII.FChart (det_top)
open PaperII.Finite78 (samples requiredGrade grade_le block_entry BlockAgreement)

theorem grade_sum (i : ℕ) (f : Fin 285 → MonomialIndex 10) :
    (∑ j, requiredGrade i (f j)) =
      ∑ d ∈ Finset.range 11, multiplicity i f d * d := by
  calc
    _ = ∑ j, ∑ d ∈ Finset.range 11, if requiredGrade i (f j) = d then d else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hd : requiredGrade i (f j) < 11 := Nat.lt_succ_of_le (grade_le i _)
      simp [hd]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      rfl

theorem grade_sum_eq (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 22) :
    (∑ j : Fin 285, requiredGrade i (fullInput j)) =
      ∑ j : Fin 285, requiredGrade i (fullRows i j).2 := by
  rw [grade_sum i (fullInput), grade_sum i (fun j => (fullRows i j).2)]
  simp only [grading_multiplicities i hi]

theorem block_det (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 22)
    (g h : ℕ → Fin 6 → ℝ) (ha : ∀ t < samples i, BlockAgreement i (g t) (h t)) :
    (sampleMatrix i g).det = (sampleMatrix i h).det := by
  refine det_top (N:=285) (sampleMatrix i g) (sampleMatrix i h) (fun j => requiredGrade i (fullInput j))
    (fun j => requiredGrade i (fullRows i j).2) (grade_sum_eq i hi) ?_
  intro r j
  exact block_entry hi (ha _ (full_sample_lt i hi r)) (fullRows i r).2 (fullInput j)


#print axioms grade_sum
#print axioms grade_sum_eq
#print axioms block_det
end PaperII.Finite10
