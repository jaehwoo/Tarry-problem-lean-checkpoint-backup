import CubicSumShapes
import AdaptiveCatalogue
import PaperILean.InverseFrameRecovery

/-! Paper II II686–690. Recover the exact factor K on the first jet,
and use bounded higher jets for the remaining two terms. -/
noncomputable section
open PaperI PaperII.Adaptive
namespace PaperII.CubicSum

/-- The physical data of a low-linear frame. Both linear cutoffs fit here. -/
structure Active (X : Set PhysicalSpace) (M K d : ℝ) (P : CoefficientSpace 3)
    (c : PhysicalSpace) (B : PositiveFrame) : Prop where
  center : c ∈ X
  inverse : ∀ i j, |B.val⁻¹ i j| ≤ 4 * d⁻¹
  first : linearJetEuclideanNorm P c B.val ≤ K
  second : jetTensorHSNorm P c B.val 2 ≤ M
  third : jetTensorHSNorm P c B.val 3 ≤ M

/-- The constants do not depend on the fine sides, the mesh or K. -/
theorem inverse_bound (X : Set PhysicalSpace) (hX : Bornology.IsBounded X)
    (M : ℝ) (hM : 1 ≤ M) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (K d R : ℝ), 0 ≤ K → 0 < d →
      ∀ (P : CoefficientSpace 3), P ∈ coefficientAnnulus 3 R →
      ∀ c B, Active X M K d P c B →
      R ≤ C * (K*d⁻¹ + (d⁻¹)^2 + (d⁻¹)^3) := by
  obtain ⟨A,hA,hi⟩ := inverseTaylor_weighted_entry_bound 3 (by decide) X hX
  refine ⟨max 1 (A*(64*M)),le_max_left _ _,?_⟩
  intro K d R hK hd P hP c B h
  have hn := hi P c B.val (4*d⁻¹) h.center B.property.ne' (by positivity) h.inverse
  rw [Finset.sum_Icc_succ_top (a:=2) (b:=2) (by decide), Finset.Icc_self, Finset.sum_singleton] at hn
  have hlin : 4 * d⁻¹ * linearJetEuclideanNorm P c B.val ≤ 4 * d⁻¹ * K :=
    mul_le_mul_of_nonneg_left h.first (by positivity)
  have hq := mul_le_mul_of_nonneg_left h.second (sq_nonneg (4*d⁻¹))
  have ht := mul_le_mul_of_nonneg_left h.third (by positivity : 0 ≤ (4*d⁻¹)^3)
  refine hP.1.trans <| hn.trans <| le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) ?_)
  · rw [mul_assoc A]
    apply mul_le_mul_of_nonneg_left _ hA.le
    refine (add_le_add hlin (add_le_add hq ht)).trans ?_
    have h1 : 4 * d⁻¹ * K ≤ 64*M * (K*d⁻¹) := by
      rw [mul_assoc, mul_comm (d⁻¹)]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : (4*d⁻¹)^2 * M ≤ 64*M * (d⁻¹)^2 := by
      calc
        _ = 16*M * (d⁻¹)^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have h3 : (4*d⁻¹)^3 * M = 64*M * (d⁻¹)^3 := by ring
    rw [h3, mul_add (64*M), mul_add (64*M), ← add_assoc]
    exact add_le_add (add_le_add h1 h2) le_rfl
  · positivity

#print axioms inverse_bound
end PaperII.CubicSum
