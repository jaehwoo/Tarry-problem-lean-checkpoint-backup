import RegularCorrectionDerivativeBounds

/-! The source-window bound gives one prescribed Euclidean correction radius
for each selected slice, uniformly over all eligible augmented states. -/

namespace PaperI.RegularCorrectionUniformSlice

open Metric RegularCorrectionActualSlice

/-- Fix the output rows, slice coordinates, augmented window and an upper bound
on eligible inverse pivots. One positive radius works for all such states. -/
theorem exists_uniform_actualSlice_radius
    {k s : ℕ} (rows : Fin s → AugmentedCoordinateIndex k) (columns : Fin s → Fin 6)
    (W M : ℝ) (hW : 0 ≤ W) (hM : 0 < M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (S : AugmentedState k), augmentedStateNorm S ≤ W →
        ∀ (hdet : ((augmentedOrbitMatrix k S).submatrix rows columns).det ≠ 0),
          ‖((euclideanPivot S rows columns hdet).symm : Slice s →L[ℝ] Slice s)‖ ≤ M →
          ∀ q ∈ closedBall (euclideanOutputMap S rows columns 0) (ρ / (2 * M)),
            ∃! u : closedBall (0 : Slice s) ρ, euclideanOutputMap S rows columns u = q := by
  obtain ⟨C, hC, hsecond⟩ :=
    RegularCorrectionDerivative.uniform_euclidean_hessian_bound rows columns
  let H := C * W
  have hH : 0 ≤ H := mul_nonneg hC hW
  have hd : 0 < H + 1 := by linarith
  let ρ := min 1 ((2 * M)⁻¹ / (H + 1))
  have hρ : 0 < ρ := lt_min_iff.mpr ⟨zero_lt_one, by positivity⟩
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hsmall : H * ρ ≤ (2 * M)⁻¹ := calc
    _ ≤ (H + 1) * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ.le
    _ ≤ (H + 1) * ((2 * M)⁻¹ / (H + 1)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hd.le
    _ = _ := by
      field_simp
      ring
  refine ⟨ρ, hρ, hρ1, fun S hS hdet hInv q hq => ?_⟩
  refine existsUnique_actualSlice_correction S rows columns hdet ρ M H hρ.le hM hH hInv
    (fun u hu => ?_) hsmall q hq
  have hu' : ‖u‖ ≤ 1 := by
    have h := mem_closedBall.mp hu
    rw [dist_zero_right] at h
    exact h.trans hρ1
  have hbound := (hsecond S u hu').trans (mul_le_mul_of_nonneg_left hS hC)
  exact hbound

#print axioms exists_uniform_actualSlice_radius

end PaperI.RegularCorrectionUniformSlice
