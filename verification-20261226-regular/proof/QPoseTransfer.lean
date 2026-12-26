import QPoseReduction
import QHaarUpper
import PatchConclusion

/-! II507–524. Assembly at the actual rational chart, derivative and Haar measure. -/
noncomputable section
namespace PaperII.Chart
open PaperI PaperII.Regular MeasureTheory

/-- Uniform six-dimensional upper comparison on every measurable parameter set. -/
theorem pose_volume :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : Sides) (U : rotationGroup3) (s : Set Six),
      MeasurableSet s → mu E (patchPose U '' s) ≤ ENNReal.ofReal (C * density E) * volume s :=
  pose_volume_of_haar measurableEmbedding_rot haar_le_volume

/-- Use exactly the fixed rows selected by the normalized projection. -/
theorem patch_minor_transport : PatchMinorTransfer :=
  fun _ _ _ _ E U a hf hg ha rows => patch_minor_transfer E U a hf hg ha rows

theorem projected_volume_of_patch (hv : PatchVolume) : ProjectedVolume :=
  projected_volume_reduction pose_volume patch_minor_transport hv

theorem normalized_volume_of_patch (hv : PatchVolume) : NormalizedVolume :=
  normalized_volume_of_projected (projected_volume_of_patch hv)

#print axioms pose_volume
#print axioms patch_minor_transport
#print axioms projected_volume_of_patch
#print axioms normalized_volume_of_patch
