import PoseVelocity
import QDegree

noncomputable section
namespace PaperII.Chart
open PaperI PaperII.Regular

theorem patch_project_smooth (F : Jet) (A : Frame) (E : Sides) (U : rotationGroup3)
    (rows : Fin 6 ↪ Out) : ContDiff ℝ 1 (project F A E U rows) :=
  projected_smooth F A E U rows (patch_bound F A E U)

/-- II520 in a bounded patch on the thickened union. The differential is computed
for a fixed expression on the full patch, using the current realized jet G. -/
theorem patch_lower {P : Vec → ℝ} {A : Frame} {F G : Jet} (E : Sides)
    (U : rotationGroup3) (a : Six) (hf : Realizes P A F)
    (hg : Realizes P (frame E (patchPose U a)) G) (ha : ∀ i, |ux a i| ≤ 1)
    {σ : ℝ} (hs : 0 < σ) (hl : Lower (J E.e (shapeRatios E) G) (σ/2)) :
    ∃ rows : Fin 6 ↪ Out, (σ/102)^6 * (density E * (1/2)) ≤
      |LinearMap.det (fderiv ℝ (project F A E U rows) a).toLinearMap| := by
  obtain ⟨rows,h⟩ := projected_fderiv_bound E U a hf hg (patch_bound F A E U) (σ := σ/2) (by positivity) hl
  refine ⟨rows,le_trans ?_ h⟩
  rw [show σ/2/51 = σ/102 by ring, ← tangent_abs]
  exact mul_le_mul_of_nonneg_left
    (tangent_bounds E (ux a 0) (ux a 1) (ux a 2) (ha 0) (ha 1) (ha 2)).1 (by positivity)

#print axioms patch_project_smooth
#print axioms patch_lower

theorem patch_minor_transfer {P : Vec → ℝ} {A : Frame} {F G : Jet}
    (E : Sides) (U : rotationGroup3) (a : Six)
    (hf : Realizes P A F) (hg : Realizes P (frame E (patchPose U a)) G)
    (ha : ∀ i, |ux a i| ≤ 1) (rows : Fin 6 ↪ Out) :
    patchState F A E U a = aug G (tensor (patchPose U a).1)
      (tensor fun ij => rotationMatrix (patchPose U a).2 ij.1 ij.2) ∧
    |((fixedJacobian E.e (shapeRatios E) G (patchPose U a).2).submatrix rows id).det| *
      (density E * (1/2)) ≤
      |LinearMap.det (fderiv ℝ (project F A E U rows) a).toLinearMap| := by
  constructor
  · rw [patchState, (moved hf _).unique hg]
  · have det_eq (L : Six →ₗ[ℝ] Six) (M : Matrix (Fin 6) (Fin 6) ℝ)
        (he : L = Matrix.toLin' M) : LinearMap.det L = M.det := by
      rw [he]
      exact LinearMap.det_toLin' M
    rw [det_eq _ _ (projected_fderiv E U a hf hg rows (patch_bound F A E U)),
      patchJacobian, Matrix.submatrix_mul _ _ rows id id Function.bijective_id,
      Matrix.submatrix_id_id, Matrix.det_mul, abs_mul, patch_tangent_abs, ← tangent_abs]
    exact mul_le_mul_of_nonneg_left
      (tangent_bounds E (ux a 0) (ux a 1) (ux a 2) (ha 0) (ha 1) (ha 2)).1 (abs_nonneg _)

#print axioms patch_minor_transfer
