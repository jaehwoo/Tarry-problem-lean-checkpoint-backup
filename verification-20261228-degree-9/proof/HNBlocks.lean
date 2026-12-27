import HEBlocks
import HNModel
import HNRows
namespace PaperII.Finite9
open PaperI
open PaperII.FChart (TopPair)
open PaperII.Finite78 (samples requiredGrade grade_le block_entry BlockAgreement)

theorem det_top (A B : Matrix Full Full ℝ)
    (a b : Full → ℕ) (h : ∑ i, a i = ∑ i, b i)
    (he : ∀ i j, TopPair (a j) (b i) (A i j) (B i j)) : A.det = B.det := by
  rw [Matrix.det_apply, Matrix.det_apply]
  refine Finset.sum_congr rfl ?_
  intro σ _
  have hx : ∏ j, A (σ j) j = ∏ j, B (σ j) j := by
    by_cases hi : ∃ j, a j < b (σ j)
    · obtain ⟨j,hj⟩ := hi
      obtain ⟨h₁,h₂⟩ := he (σ j) j hj.le
      rw [Finset.prod_eq_zero (f := fun k => A (σ k) k) (Finset.mem_univ j) (h₂ hj),
          Finset.prod_eq_zero (f := fun k => B (σ k) k) (Finset.mem_univ j) (h₁.symm.trans (h₂ hj))]
    push_neg at hi
    apply Finset.prod_congr rfl
    intro j _
    refine (he (σ j) j (le_of_not_gt ?_)).1
    intro hj
    have hlt : ∑ i, b (σ i) < ∑ i, a i :=
      Finset.sum_lt_sum (fun i _ => hi i) ⟨j,Finset.mem_univ _,hj⟩
    rw [Equiv.sum_comp σ b,h] at hlt
    exact (lt_irrefl _) hlt
  rw [hx]

theorem grade_sum (i : ℕ) (f : Full → MonomialIndex 9) :
    (∑ j, requiredGrade i (f j)) =
      ∑ d ∈ Finset.range 10, multiplicity i f d * d := by
  calc
    _ = ∑ j, ∑ d ∈ Finset.range 10, if requiredGrade i (f j) = d then d else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hd : requiredGrade i (f j) < 10 := Nat.lt_succ_of_le (grade_le i _)
      simp [hd]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      rfl

theorem grade_sum_eq (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 22) :
    (∑ j, requiredGrade i (fullInput j)) =
      ∑ j, requiredGrade i (fullRows i j).2 := by
  rw [grade_sum i (fullInput), grade_sum i (fun j => (fullRows i j).2)]
  simp only [grading_multiplicities i hi]

theorem block_det (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 22)
    (g h : ℕ → Fin 6 → ℝ) (ha : ∀ t < samples i, BlockAgreement i (g t) (h t)) :
    (sampleMatrix i g).det = (sampleMatrix i h).det := by
  refine det_top _ _ (fun j => requiredGrade i (fullInput j))
    (fun j => requiredGrade i (fullRows i j).2) (grade_sum_eq i hi) ?_
  intro r j
  exact block_entry hi (ha _ (full_sample_lt i hi r)) (fullRows i r).2 (fullInput j)


#print axioms det_top
#print axioms grade_sum
#print axioms grade_sum_eq
#print axioms block_det
end PaperII.Finite9
