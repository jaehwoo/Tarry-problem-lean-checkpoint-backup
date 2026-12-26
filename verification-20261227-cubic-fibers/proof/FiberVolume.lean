import FiberVolumeLocal
import FiberRootSharp

/-! S506–525. The degree bound is row-wise on numerators and denominators.
No extension of the rational formula across poles outside U is needed. -/
noncomputable section
namespace PaperI.PlanarPacket.Projected
open MeasureTheory Set MvPolynomial
open scoped ENNReal

/-- The projected determinant is the corresponding row minor of the Jacobian. -/
theorem coord_minor {k n : ℕ} {F : (Fin k → ℝ) → (Fin n → ℝ)}
    {x : Fin k → ℝ} (h : DifferentiableAt ℝ F x) (r : Fin k ↪ Fin n) :
    detAt (coordProjection r ∘ F) x =
      ((LinearMap.toMatrix' (fderiv ℝ F x).toLinearMap).submatrix r id).det := by
  let p : (Fin n → ℝ) →L[ℝ] (Fin k → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (r i)
  change detAt (p ∘ F) x = _
  rw [detAt, (p.hasFDerivAt.comp x h.hasFDerivAt).fderiv, ← LinearMap.det_toMatrix']
  apply congrArg Matrix.det
  ext i j
  simp only [Matrix.submatrix_apply, LinearMap.toMatrix'_apply, id_eq]
  rfl

theorem rational_volume {k n D : ℕ} {F : (Fin k → ℝ) → (Fin n → ℝ)}
    {U E : Set (Fin k → ℝ)} (hu : IsOpen U)
    (hp : ∀ i : Fin n, ∃ p q : MvPolynomial (Fin k) ℝ,
      p.totalDegree ≤ D ∧ q.totalDegree ≤ D ∧
      ∀ x ∈ U, eval x q ≠ 0 ∧ F x i = eval x p / eval x q)
    (he : MeasurableSet E) (heu : E ⊆ U) {κ : ℝ} (hk : 0 < κ)
    (hm : ∀ x ∈ E, ∃ r : Fin k ↪ Fin n, κ ≤ |detAt (coordProjection r ∘ F) x|)
    {W : Set (Fin n → ℝ)} (hw : MapsTo F E W) {V : ℝ≥0∞}
    (hv : ∀ r : Fin k ↪ Fin n, volume (coordProjection r '' W) ≤ V) :
    volume E ≤ (Nat.card (Fin k ↪ Fin n) : ℝ≥0∞) * ((D : ℝ≥0∞)^k * V / ENNReal.ofReal κ) := by
  have h := coordinate_volume_bound (F := F) (N := D^k) hu he heu
    (fun r _ hx => rational_smooth_at (D := D) (f := coordProjection r ∘ F) hu (fun i => hp (r i)) hx)
    (fun r => sharp_rational_fibers_on (D := D) (f := coordProjection r ∘ F) hu (fun i => hp (r i)))
    hk hm hw hv
  simpa only [Nat.cast_pow] using h

#print axioms coord_minor
#print axioms rational_volume
end PaperI.PlanarPacket.Projected
