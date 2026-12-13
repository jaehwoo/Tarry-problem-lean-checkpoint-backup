import PaperILean.OriginalModelBoxAdmissibility
import PaperILean.OrderedSingularComparison

noncomputable section
namespace PaperI
open scoped Matrix

theorem originalUpper_ordered_physical_singular_values
    (B C : PositiveFrame) (g : Fin 6 → ℝ) (e f : Fin 3 → ℝ)
    (hC : C.val = B.val * originalUpperLinearMatrix g)
    (he : HasFrameSingularValues B e) (hf : HasFrameSingularValues C f)
    (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2)
    (hf01 : f 0 ≤ f 1) (hf12 : f 1 ≤ f 2)
    (L D : ℝ) (hL : 0 ≤ L) (hD : 0 < D)
    (hforward : matrixFullHSNorm (originalUpperLinearMatrix g)ᵀ ≤ L)
    (hinverse : matrixFullHSNorm (originalUpperLinearMatrix (originalUpperAffineInv g))ᵀ ≤ D) :
    ∀ i, e i / D ≤ f i ∧ f i ≤ L * e i := by
  have hB : B.val = C.val * originalUpperLinearMatrix (originalUpperAffineInv g) := by
    rw [hC, Matrix.mul_assoc, (originalUpperLinearMatrix_inverse' g).2, Matrix.mul_one]
  have hu := ordered_frame_singular_values_le_of_transpose_norm B C e f
    he hf he01 he12 hf01 hf12 L hL (by
      intro u
      rw [hC, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
      exact (physicalEuclideanNorm_mulVec_le_fullHS _ _).trans
        (mul_le_mul_of_nonneg_right hforward (physicalEuclideanNorm_nonneg _)))
  have hl := ordered_frame_singular_values_le_of_transpose_norm C B f e
    hf he hf01 hf12 he01 he12 D hD.le (by
      intro u
      rw [hB, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
      exact (physicalEuclideanNorm_mulVec_le_fullHS _ _).trans
        (mul_le_mul_of_nonneg_right hinverse (physicalEuclideanNorm_nonneg _)))
  intro i
  exact ⟨(div_le_iff₀ hD).mpr (by rw [mul_comm]; exact hl i), hu i⟩

theorem originalUpper_physical_matrix_fullHS_transpose (g : Fin 6 → ℝ) :
    matrixFullHSNorm (originalUpperLinearMatrix g)ᵀ =
      matrixFullHSNorm (originalUpperLinearMatrix g) := by
  apply (sq_eq_sq₀ (matrixFullHSNorm_nonneg _) (matrixFullHSNorm_nonneg _)).mp
  rw [matrixFullHSNorm_sq, matrixFullHSNorm_sq]
  simp only [Matrix.transpose_apply]
  exact Finset.sum_comm

end PaperI

#print axioms PaperI.originalUpper_ordered_physical_singular_values
#print axioms PaperI.originalUpper_physical_matrix_fullHS_transpose
