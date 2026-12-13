import RegularCorrectionQuantitative
import RegularCorrectionDerivative

/-! The I1422 correction equation in the actual Euclidean slice and augmented
selected-output coordinates, with its quantitative closed-ball solution. -/

noncomputable section
namespace PaperI.RegularCorrectionActualSlice

open Metric
open RegularCorrectionDerivative

abbrev Slice (s : ℕ) := EuclideanSpace ℝ (Fin s)

private def sliceCoordinates (s : ℕ) : Slice s ≃L[ℝ] (Fin s → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin s => ℝ)

/-- The original selected output equation, expressed with Euclidean norms. -/
def euclideanOutputMap {k s : ℕ} (S : AugmentedState k)
    (rows : Fin s → AugmentedCoordinateIndex k) (columns : Fin s → Fin 6)
    (u : Slice s) : Slice s :=
  (sliceCoordinates s).symm (outputMap S rows columns (sliceCoordinates s u))

/-- The original invertible minor in the Euclidean model of the slice. -/
def euclideanPivot {k s : ℕ} (S : AugmentedState k)
    (rows : Fin s → AugmentedCoordinateIndex k) (columns : Fin s → Fin 6)
    (hdet : ((augmentedOrbitMatrix k S).submatrix rows columns).det ≠ 0) :
    Slice s ≃L[ℝ] Slice s :=
  (sliceCoordinates s).trans ((selectedPivot S rows columns hdet).trans
    (sliceCoordinates s).symm)

/-- Inserting a slice into the six original coordinates preserves its Euclidean radius. -/
theorem euclidean_sliceInclusion_norm {s : ℕ} (columns : Fin s → Fin 6)
    (hcolumns : Function.Injective columns) (u : Slice s) :
    ‖(sliceCoordinates 6).symm (sliceInclusion columns (sliceCoordinates s u))‖ = ‖u‖ := by
  classical
  let r := sliceInclusion columns (sliceCoordinates s u)
  have hr (j : Fin 6) : r j = ∑ i : Fin s, if j = columns i then u i else 0 := by
    simp [r, sliceInclusion, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, ite_mul,
      sliceCoordinates]
  have hnot (j : Fin 6) (hj : j ∉ Finset.univ.image columns) : r j = 0 := by
    rw [hr]
    apply Finset.sum_eq_zero
    intro i _
    have hi : j ≠ columns i := by
      intro h
      apply hj
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩
    rw [if_neg hi]
  have hcol (i : Fin s) : r (columns i) = u i := by
    rw [hr, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      exact if_neg (fun h => hj (hcolumns h.symm))
    · simp
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  change ∑ j : Fin 6, ‖r j‖ ^ 2 = ∑ i : Fin s, ‖u i‖ ^ 2
  calc
    _ = ∑ j ∈ Finset.univ.image columns, ‖r j‖ ^ 2 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      simp [hnot j hj]
    _ = ∑ i : Fin s, ‖r (columns i)‖ ^ 2 :=
      Finset.sum_image (fun _ _ _ _ h => hcolumns h)
    _ = _ := by simp only [hcol]

theorem contDiff_euclideanOutputMap {k s : ℕ} (S : AugmentedState k)
    (rows : Fin s → AugmentedCoordinateIndex k) (columns : Fin s → Fin 6) :
    ContDiff ℝ ⊤ (euclideanOutputMap S rows columns) :=
  (sliceCoordinates s).symm.contDiff.comp
    ((contDiff_outputMap S rows columns).comp (sliceCoordinates s).contDiff)

theorem euclideanOutputMap_hasFDerivAt_zero {k s : ℕ} (S : AugmentedState k)
    (rows : Fin s → AugmentedCoordinateIndex k) (columns : Fin s → Fin 6)
    (hdet : ((augmentedOrbitMatrix k S).submatrix rows columns).det ≠ 0) :
    HasFDerivAt (euclideanOutputMap S rows columns)
      (euclideanPivot S rows columns hdet : Slice s →L[ℝ] Slice s) 0 := by
  have h := outputMap_hasFDerivAt_selectedPivot S rows columns hdet
  have h' := h.comp (0 : Slice s) (sliceCoordinates s : Slice s →L[ℝ] (Fin s → ℝ)).hasFDerivAt
  exact ((sliceCoordinates s).symm : (Fin s → ℝ) →L[ℝ] Slice s).hasFDerivAt.comp
    (0 : Slice s) h'

/-- Once the inverse and Hessian bounds for the selected literal slice are given,
every target in the explicit Euclidean target ball has exactly one correction
in the entire prescribed Euclidean source ball. -/
theorem existsUnique_actualSlice_correction
    {k s : ℕ} (S : AugmentedState k)
    (rows : Fin s → AugmentedCoordinateIndex k) (columns : Fin s → Fin 6)
    (hdet : ((augmentedOrbitMatrix k S).submatrix rows columns).det ≠ 0)
    (radius M H : ℝ) (hradius : 0 ≤ radius) (hM : 0 < M) (hH : 0 ≤ H)
    (hinverse :
      ‖((euclideanPivot S rows columns hdet).symm : Slice s →L[ℝ] Slice s)‖ ≤ M)
    (hsecond : ∀ u ∈ closedBall (0 : Slice s) radius,
      ‖fderiv ℝ (fderiv ℝ (euclideanOutputMap S rows columns)) u‖ ≤ H)
    (hsmall : H * radius ≤ (2 * M)⁻¹)
    (q : Slice s) (hq : q ∈ closedBall (euclideanOutputMap S rows columns 0)
      (radius / (2 * M))) :
    ∃! u : closedBall (0 : Slice s) radius, euclideanOutputMap S rows columns u = q := by
  let f := euclideanOutputMap S rows columns
  have hSmooth : ContDiff ℝ ⊤ f := contDiff_euclideanOutputMap S rows columns
  have hDiff := hSmooth.differentiable (by simp)
  have hDiff' := (hSmooth.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ ⊤ by simp)).differentiable
    (by rfl)
  exact RegularCorrectionQuantitative.existsUnique_correction_of_second_derivative_bound
    f (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f)) (euclideanPivot S rows columns hdet) 0 radius M H
    hradius hM hH hinverse (euclideanOutputMap_hasFDerivAt_zero S rows columns hdet).fderiv
    (fun x _ => (hDiff x).hasFDerivAt) (fun x _ => (hDiff' x).hasFDerivAt) hsecond hsmall q hq

#print axioms euclidean_sliceInclusion_norm
#print axioms contDiff_euclideanOutputMap
#print axioms euclideanOutputMap_hasFDerivAt_zero
#print axioms existsUnique_actualSlice_correction

end PaperI.RegularCorrectionActualSlice
