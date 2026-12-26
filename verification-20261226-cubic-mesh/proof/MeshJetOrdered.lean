import MeshJetWindow
import PaperILean.FrameSingularDecomposition
/-! Passing from the selected representative to ordered singular axes.
Both relative norms survive right rotation, even with repeated lengths. -/
open PaperI PaperII.Regular PaperII.AdaptiveTail
open scoped Matrix Matrix.L2OpNorm
noncomputable section
namespace PaperII.CubicSum

theorem ordered_reference (P : CoefficientSpace 3) (c : PhysicalSpace) (L : ℝ)
    (hL : 0 < L) (B : PositiveFrame)
    (hf : ‖(minimizingFrame P c L hL).val⁻¹ * B.val‖ ≤ 2)
    (hg : ‖B.val⁻¹ * (minimizingFrame P c L hL).val‖ ≤ 2) :
    ∃ (E : PositiveFrame) (O : rotationGroup3) (d : Fin 3 → ℝ),
      (∀ i, 0 < d i) ∧ Monotone d ∧ E.val = rotationMatrix O * Matrix.diagonal d ∧
      (∀ D : PositiveFrame, FrameEnergy P c L E.val ≤ FrameEnergy P c L D.val) ∧
      ‖B.val⁻¹ * E.val‖ ≤ 2 ∧ ‖(B.val⁻¹ * E.val)⁻¹‖ ≤ 2 := by
  let A := minimizingFrame P c L hL
  obtain ⟨d,hd,h₀,h₁,_,O,V,hS⟩ := exists_ordered_specialOrthogonal_singular_decomposition A
  let U := rotationMatrix V
  let E : PositiveFrame := ⟨A.val * U, positiveDet_right_specialOrthogonal _ _
    A.property (rotationMatrix_det V)⟩
  have hu : U ∈ unitary Matrix3 := by
    have hs : star U = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial _
    exact ⟨by rw [hs]; exact Matrix.mul_eq_one_comm.mp (rotationMatrix_orthogonal V),
      by rw [hs]; exact rotationMatrix_orthogonal V⟩
  refine ⟨E,O,d,hd,?_,?_,?_,?_,?_⟩
  · apply Fin.monotone_iff_le_succ.mpr
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
  · change A.val * rotationMatrix V = _
    rw [hS, Matrix.mul_assoc, Matrix.mul_eq_one_comm.mp (rotationMatrix_orthogonal V),
      Matrix.mul_one]
  · intro D
    change FrameEnergy P c L (A.val * rotationMatrix V) ≤ _
    rw [FrameEnergy_right_specialOrthogonal P c L _ _ (rotationMatrix_orthogonal V)
      (rotationMatrix_det V)]
    exact minimizingFrame_is_minimum P c L hL D
  · change ‖B.val⁻¹ * (A.val * U)‖ ≤ 2
    rw [← Matrix.mul_assoc,CStarRing.norm_mul_mem_unitary _ hu]
    exact hg
  · have hu' : U⁻¹ = star U := Matrix.inv_eq_left_inv hu.1
    change ‖(B.val⁻¹ * (A.val * U))⁻¹‖ ≤ 2
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hu', Matrix.nonsing_inv_nonsing_inv _
      (isUnit_iff_ne_zero.mpr B.property.ne'), Matrix.mul_assoc,
      CStarRing.norm_mem_unitary_mul _ (unitary.star_mem hu)]
    exact hf

def jetFloor (c : ℝ) (A : ℕ) (L K : ℝ) :=
  min 1 (min (c * K⁻¹^A) (c * (L / small K)^A))

theorem jetFloor_bounds {c : ℝ} (A : ℕ) {L K : ℝ} (hc : 0 < c) (hL : 0 < L) (hK : 1 ≤ K) :
    0 < jetFloor c A L K ∧ jetFloor c A L K ≤ 1 := by
  have hk : 0 < K := zero_lt_one.trans_le hK
  refine ⟨?_,min_le_left _ _⟩
  unfold jetFloor small
  exact lt_min zero_lt_one (lt_min (by positivity) (by positivity))

#print axioms ordered_reference
#print axioms jetFloor_bounds
end PaperII.CubicSum
