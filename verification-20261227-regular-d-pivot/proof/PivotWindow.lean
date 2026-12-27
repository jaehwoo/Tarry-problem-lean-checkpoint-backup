import DBorel

/-! II781–785. The event is defined before the choice of mode. The fixed
RQ presentation is an argument, as is the power in the lower bound. -/
noncomputable section
open PaperI PaperI.RegularSectionDifferential PaperI.GlobalChart PaperI.ChartSelection PaperI.FittedRateErrorStage
open PaperI.OriginalNets PaperII.LowDegrees PaperII.CurveSection PaperII.Quartic
open scoped Classical
namespace PaperII.DChart.Pivot

theorem columns {k : ℕ} (S : AugmentedState k) (u : AugmentedCoordinateIndex k) :
    omittedComplement 3 S u = ![augmentedOrbitMatrix k S u 0, augmentedOrbitMatrix k S u 1,
      augmentedOrbitMatrix k S u 2, augmentedOrbitMatrix k S u 4, augmentedOrbitMatrix k S u 5] := by
  funext i
  fin_cases i <;> rfl

def window (P : ℝ) (a : ℕ) (ℓ : Fin 3 → ℝ) (g : Gp) (Y : CoefficientSpace 4) : Prop :=
  (P^a)⁻¹ ≤ pivotMin (augmentedPullback (FollowLabel.diagonalState ℓ Y) g) 3

theorem window_closed (P : ℝ) (a : ℕ) (ℓ : Fin 3 → ℝ) (g : Gp) :
    IsClosed {Y | window P a ℓ g Y} := by
  have hc : Continuous (fun Y : CoefficientSpace 4 =>
      augmentedStateCoordinates 4 (FollowLabel.diagonalState ℓ Y)) := by
    refine continuous_pi ?_
    rintro (i|i|i)
    · exact (continuous_apply i).comp
        (affineCoefficientMap 4 0 (Matrix.diagonal ℓ)).continuous_of_finiteDimensional
    · exact (continuous_const : Continuous (fun _ : CoefficientSpace 4 => (0:ℝ)))
    · exact (continuous_const : Continuous (fun _ : CoefficientSpace 4 => Matrix.diagonal ℓ i.1 i.2))
  exact isClosed_le continuous_const ((pivot_continuous 4 3).comp
    (PaperI.CorrectionMotion.continuous_action (FollowLabel.diagonalState ℓ) (fun _ => g) hc continuous_const))

#print axioms columns
#print axioms window_closed
end PaperII.DChart.Pivot
