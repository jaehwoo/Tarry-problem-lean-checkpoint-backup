import ProjectionBox
import QPatch

noncomputable section
namespace PaperII.Chart
open PaperI PaperII.Regular MeasureTheory

/-- The chart-wise Lebesgue estimate in II520, in the notation of S506–525.
One constant applies to all parameters and the selected rows may depend on a. -/
def PatchVolume : Prop :=
  ∃ L : ℝ, 0 < L ∧
    ∀ (F : Jet) (A : Frame) (E : Sides) (U : rotationGroup3) (t : Set Six)
      (w : Out → ℝ) (V₀ κ : ℝ),
      MeasurableSet t → (∀ j, 0 < w j) → 0 < V₀ → 0 < κ →
      (∀ rows : Fin 6 ↪ Out, volume (rowBox w rows) ≤ ENNReal.ofReal V₀) →
      (∀ a ∈ t, (∀ j, |patchState F A E U a j| ≤ w j) ∧
        ∃ rows : Fin 6 ↪ Out, κ ≤ |LinearMap.det
          (fderiv ℝ (fun b : Six => fun i : Fin 6 => patchState F A E U b (rows i)) a).toLinearMap|) →
      volume t ≤ ENNReal.ofReal (L*V₀/κ)

#print axioms PatchVolume
