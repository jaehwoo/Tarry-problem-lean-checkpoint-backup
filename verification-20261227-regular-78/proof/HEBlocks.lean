import HEBlockDefs
import HEGrades
import HEWeight

/-! II1477. Determinant independence on the saved minors. The P_a result
is on the b=d=0 slice, as in the sextic comparison, since otherwise z can
enter the first or second coordinate. No approximation is made here. -/
noncomputable section
open PaperI
open PaperII.FChart (TopPair det_top)
namespace PaperII.Finite78

def blockWeight : ℕ → Weight
  | 1 | 6 => ⟨1,1,1⟩
  | 10 | 11 => ⟨1,1,0⟩
  | 12 | 13 => ⟨0,1,0⟩
  | 15 => ⟨0,0,1⟩
  | 17 | 18 => ⟨1,0,1⟩
  | _ => ⟨0,0,0⟩

/-- In coordinate order a,b,c,d,e,f. Cases without a grading argument
require identical states. -/
def BlockAgreement (i : ℕ) (g h : Fin 6 → ℝ) : Prop := match i with
  | 1 | 6 => g 0 = h 0 ∧ g 1 = h 1 ∧ g 3 = h 3
  | 10 | 11 => g 0 = h 0 ∧ g 5 = h 5
  | 12 | 13 => g 0 = 0 ∧ h 0 = 0 ∧ g 1 = h 1 ∧ g 2 = h 2 ∧ g 5 = h 5
  | 15 => g 1 = 0 ∧ h 1 = 0 ∧ g 3 = 0 ∧ h 3 = 0 ∧ g 0 = h 0 ∧ g 2 = h 2 ∧ g 4 = h 4
  | 17 | 18 => g 3 = 0 ∧ h 3 = 0 ∧ g 1 = h 1 ∧ g 4 = h 4
  | _ => g = h

theorem blockWeight_degree {k i : ℕ} (hi : 1 ≤ i ∧ i ≤ 22) (α : MonomialIndex k) :
    (blockWeight i).degree (monomialExponent α) = requiredGrade i α := by
  obtain ⟨h₁,h₂⟩ := hi
  interval_cases i <;>
    simp [blockWeight,Weight.degree,monomialExponent,requiredGrade,totalDegree,Fin.sum_univ_three]

theorem blockCompatible {i : ℕ} (hi : 1 ≤ i ∧ i ≤ 22) {g h : Fin 6 → ℝ}
    (ha : BlockAgreement i g h) : (blockWeight i).Compatible g h := by
  obtain ⟨h₁,h₂⟩ := hi
  interval_cases i <;>
    simp [blockWeight,Weight.Compatible,TopPair,BlockAgreement] at ha ⊢ <;> aesop

theorem grade_sum {k : ℕ} (i : ℕ) (f : Fin (size78 k) → MonomialIndex k) :
    (∑ j, requiredGrade i (f j)) =
      ∑ d ∈ Finset.range (k+1), multiplicity i f d * d := by
  calc
    _ = ∑ j, ∑ d ∈ Finset.range (k+1), if requiredGrade i (f j) = d then d else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hd : requiredGrade i (f j) < k+1 := Nat.lt_succ_of_le (grade_le i _)
      simp [hd]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      rfl

theorem grade_sum_eq (k i : ℕ) (hk : k = 7 ∨ k = 8) (hi : 1 ≤ i ∧ i ≤ 22) :
    (∑ j, requiredGrade i (inputIndex k j)) =
      ∑ j, requiredGrade i (literalRows k i j).2 := by
  rw [grade_sum i (inputIndex k), grade_sum i (fun j => (literalRows k i j).2)]
  simp only [grading_multiplicities k i hk hi]

theorem block_entry {k i : ℕ} (hi : 1 ≤ i ∧ i ≤ 22) {g h : Fin 6 → ℝ}
    (ha : BlockAgreement i g h) (ν μ : MonomialIndex k) :
    TopPair (requiredGrade i μ) (requiredGrade i ν)
      (SamplingScaling.entry k (SamplingScaling.sourceShift g) (SamplingScaling.sourceLinear g) ν μ)
      (SamplingScaling.entry k (SamplingScaling.sourceShift h) (SamplingScaling.sourceLinear h) ν μ) := by
  rw [← blockWeight_degree hi μ, ← blockWeight_degree hi ν]
  exact Weight.entry g h (blockCompatible hi ha) ν μ

theorem block_det (k i : ℕ) (hk : k = 7 ∨ k = 8) (hi : 1 ≤ i ∧ i ≤ 22)
    (g h : ℕ → Fin 6 → ℝ) (ha : ∀ t < samples i, BlockAgreement i (g t) (h t)) :
    (sampleMatrix k i g).det = (sampleMatrix k i h).det := by
  refine det_top _ _ (fun j => requiredGrade i (inputIndex k j))
    (fun j => requiredGrade i (literalRows k i j).2) (grade_sum_eq k i hk hi) ?_
  intro r j
  exact block_entry hi (ha _ (sample_lt k i hk hi r)) (literalRows k i r).2 (inputIndex k j)

#print axioms blockWeight_degree
#print axioms blockCompatible
#print axioms grade_sum
#print axioms grade_sum_eq
#print axioms block_entry
#print axioms block_det
end PaperII.Finite78
