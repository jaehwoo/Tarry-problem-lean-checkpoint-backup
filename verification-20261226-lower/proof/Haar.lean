import PaperILean.RotationOrientationFrames
import PaperILean.EllipsoidRealVolume
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace PaperII.Regular
open MeasureTheory PaperI
abbrev Pose := PhysicalSpace × rotationGroup3

/-- Positive ordered side lengths. No lower bound on side ratios. -/
structure Sides where
  e : Fin 3 → ℝ
  pos : ∀ i, 0 < e i
  first : e 0 ≤ e 1
  last : e 1 ≤ e 2

def diag (E : Sides) : PositiveFrame := positiveDiagonalFrame E.e E.pos
def physical (E : Sides) (p : Pose) : PositiveFrame := rotatedPositiveFrame (diag E) p.2
def window (E : Sides) (p : Pose) (s : ℝ) : Set Pose :=
  frameBall p.1 s (physical E p).val ×ˢ rotationNeighborhoodTranslate (diag E) s p.2

theorem measurable_window (E : Sides) (p : Pose) {s : ℝ} (hs : 0 < s) :
    MeasurableSet (window E p s) :=
  (frameBall_measurableSet p.1 s hs (physical E p)).prod
    (rotationNeighborhoodTranslate_measurableSet _ _ _)

def ratio (E : Sides) : ℝ := (E.e 0 / E.e 2)^2
theorem ratio_eq (E : Sides) :
    ratio E = (E.e 0 / E.e 1) * (E.e 0 / E.e 2) * (E.e 1 / E.e 2) := by
  unfold ratio
  have he := E.pos 1
  have hf := E.pos 2
  field_simp
  ring

theorem ratio_pos (E : Sides) : 0 < ratio E :=
  pow_pos (div_pos (E.pos 0) (E.pos 2)) 2

theorem physical_det (E : Sides) (p : Pose) :
    (physical E p).val.det = (diag E).val.det := by
  change (rotationMatrix p.2 * (diag E).val).det = _
  rw [Matrix.det_mul, rotationMatrix_det, one_mul]

def density (E : Sides) : ℝ := ((diag E).val.det * ratio E)⁻¹
theorem density_pos (E : Sides) : 0 < density E :=
  inv_pos.mpr (mul_pos (diag E).property (ratio_pos E))

/-- II483. The rotation factor is the fixed probability Haar measure. -/
def mu (E : Sides) : Measure Pose :=
  ENNReal.ofReal (density E) • (volume.prod rotationHaarMeasure)

theorem mu_window (E : Sides) (p : Pose) {s : ℝ} (hs : 0 < s) :
    (mu E).real (window E p s) =
      density E * (s^3 * (diag E).val.det * volume.real physicalUnitBall) *
        (rotationHaarMeasure (rotationNeighborhood (diag E) s)).toReal := by
  haveI := rotationHaarMeasure_isProbabilityMeasure
  unfold mu window
  rw [Measure.real, Measure.smul_apply, smul_eq_mul, Measure.prod_prod,
    rotationNeighborhoodTranslate_measure, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (density_pos E).le, ← mul_assoc]
  change density E * volume.real (frameBall p.1 s (physical E p).val) * _ = _
  rw [frameBall_volumeReal p.1 s hs.le (physical E p), physical_det]

theorem cancel_density (E : Sides) (s b : ℝ) :
    density E * (s^3 * (diag E).val.det * volume.real physicalUnitBall) *
      (b * s^3 * ratio E) = (b * volume.real physicalUnitBall) * s^6 := by
  have hd : density E * ((diag E).val.det * ratio E) = 1 :=
    inv_mul_cancel₀ (mul_pos (diag E).property (ratio_pos E)).ne'
  calc
    _ = (density E * ((diag E).val.det * ratio E)) *
          ((b * volume.real physicalUnitBall) * s^6) := by ring
    _ = _ := by rw [hd, one_mul]

/-- II489, actual product neighborhoods with the normalized Haar measure. -/
theorem uniform_volume :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ (E : Sides) (p : Pose) (s : ℝ),
      0 < s → s < 1/10 →
      c*s^6 ≤ (mu E).real (window E p s) ∧ (mu E).real (window E p s) ≤ C*s^6 := by
  obtain ⟨c,C,hc,hC,h⟩ := rotationHaarMeasure_diagonal_neighborhood_bounds_real
  have hp := physicalUnitBall_volumeReal_pos
  refine ⟨c * volume.real physicalUnitBall, C * volume.real physicalUnitBall,
    mul_pos hc hp, mul_le_mul_of_nonneg_right hC hp.le, fun E p s hs hs' => ?_⟩
  obtain ⟨h₁,h₂⟩ := h E.e E.pos E.first E.last s hs hs'
  have h0 := mul_pos (density_pos E)
    (mul_pos (mul_pos (pow_pos hs 3) (diag E).property) hp)
  rw [mu_window E p hs, ← cancel_density E s c, ← cancel_density E s C]
  exact ⟨mul_le_mul_of_nonneg_left h₁ h0.le, mul_le_mul_of_nonneg_left h₂ h0.le⟩

#print axioms uniform_volume

theorem window_open (E : Sides) (p : Pose) {s : ℝ} (hs : 0 < s) :
    IsOpen (window E p s) := by
  haveI := rotationGroup3_isTopologicalGroup
  exact (frameBall_isOpen p.1 s hs (physical E p)).prod
    (isOpenMap_mul_left p.2 _ (rotationNeighborhood_isOpen (diag E) s))

theorem window_center (E : Sides) (p : Pose) {s : ℝ} (hs : 0 < s) :
    p ∈ window E p s :=
  ⟨mem_frameBall_of_normalized_displacement (physical E p) p.1 p.1 s hs
    (by simpa [physicalEuclideanNorm_zero] using hs),
   self_mem_rotationNeighborhoodTranslate (diag E) s hs p.2⟩

theorem window_nhds (E : Sides) (p : Pose) {s : ℝ} (hs : 0 < s) :
    window E p s ∈ nhds p := (window_open E p hs).mem_nhds (window_center E p hs)
