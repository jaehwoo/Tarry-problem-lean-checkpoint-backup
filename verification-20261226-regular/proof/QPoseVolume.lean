import QPatch
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi

/-! II483 and II520. Pass from three-dimensional Haar comparison to the
actual six-dimensional normalized frame measure. The domain can be any
measurable set of chart parameters, including nonrectangular sets. -/
noncomputable section
namespace PaperII.Chart
open PaperII.Regular PaperI MeasureTheory Set

/-- Split translation and angular input in precisely the order used by tx and ux. -/
def splitSix : Six ≃ᵐ (Vec × Vec) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (3+3) => ℝ)
    (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin (3+3))).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 3 ⊕ Fin 3 => ℝ))

theorem splitSix_apply (a : Six) :
    splitSix a = ((fun i => tx a i), (fun i => ux a i)) := rfl

theorem splitSix_preserving : MeasurePreserving splitSix volume volume :=
  (MeasurePreserving.symm _ (volume_measurePreserving_piCongrLeft
    (fun _ : Fin (3+3) => ℝ) (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin (3+3)))).trans
    (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 3 ⊕ Fin 3 => ℝ))

theorem splitSix_volume (s : Set Six) : volume (splitSix '' s) = volume s := by
  rw [splitSix.image_eq_preimage]
  exact (MeasurePreserving.symm splitSix splitSix_preserving).measure_preimage_equiv s

def turn (U : rotationGroup3) : Vec × Vec → Pose :=
  Prod.map id (fun w => U * rot w)

theorem turn_embedding (hrot : MeasurableEmbedding rot) (U : rotationGroup3) :
    MeasurableEmbedding (turn U) := by
  haveI := rotationGroup3_isTopologicalGroup
  exact MeasurableEmbedding.id.prodMap ((measurableEmbedding_mulLeft U).comp hrot)

theorem patchPose_embedding (hrot : MeasurableEmbedding rot) (U : rotationGroup3) :
    MeasurableEmbedding (patchPose U) :=
  (turn_embedding hrot U).comp splitSix.measurableEmbedding

/-- Sections must be taken at the same physical center. -/
theorem turn_section (U : rotationGroup3) (t : Set (Vec × Vec)) (x : Vec) :
    Prod.mk x ⁻¹' (turn U '' t) = (fun w => U * rot w) '' (Prod.mk x ⁻¹' t) := by
  ext O
  constructor
  · rintro ⟨⟨y,w⟩,hw,h⟩
    change (y,U * rot w) = (x,O) at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨w,hw,rfl⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨(x,w),hw,rfl⟩

theorem turn_volume (hrot : MeasurableEmbedding rot) {C : ℝ} (U : rotationGroup3)
    (hh : ∀ s : Set Vec, rotationHaarMeasure ((fun w => U * rot w) '' s) ≤
      ENNReal.ofReal C * volume s) (t : Set (Vec × Vec)) (ht : MeasurableSet t) :
    volume.prod rotationHaarMeasure (turn U '' t) ≤ ENNReal.ofReal C * volume t := by
  haveI := rotationHaarMeasure_isProbabilityMeasure
  have hm := (turn_embedding hrot U).measurableSet_image.mpr ht
  rw [Measure.prod_apply hm, Measure.volume_eq_prod Vec Vec, Measure.prod_apply ht,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  change rotationHaarMeasure (Prod.mk x ⁻¹' (turn U '' t)) ≤
    ENNReal.ofReal C * volume (Prod.mk x ⁻¹' t)
  rw [turn_section]
  exact hh _

/-- The weight in the target is exactly the normalized density in II483.
The constant is fixed before the sides, left translate and parameter set. -/
theorem pose_volume_of_haar (hrot : MeasurableEmbedding rot)
    (hh : ∃ C : ℝ, 0 < C ∧ ∀ (U : rotationGroup3) (s : Set Vec),
      rotationHaarMeasure ((fun w => U * rot w) '' s) ≤ ENNReal.ofReal C * volume s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : Sides) (U : rotationGroup3) (s : Set Six),
      MeasurableSet s → mu E (patchPose U '' s) ≤ ENNReal.ofReal (C * density E) * volume s := by
  obtain ⟨C,hC,h⟩ := hh
  refine ⟨C,hC,fun E U s hs => ?_⟩
  have hm := turn_volume hrot U (h U) (splitSix '' s) (splitSix.measurableSet_image.mpr hs)
  rw [splitSix_volume, ← Set.image_comp] at hm
  change volume.prod rotationHaarMeasure (patchPose U '' s) ≤ ENNReal.ofReal C * volume s at hm
  rw [mu, Measure.smul_apply, smul_eq_mul, mul_comm C (density E),
    ENNReal.ofReal_mul (density_pos E).le, mul_assoc]
  exact mul_le_mul_left' hm _

#print axioms splitSix_apply
#print axioms splitSix_preserving
#print axioms splitSix_volume
#print axioms turn_embedding
#print axioms patchPose_embedding
#print axioms turn_section
#print axioms turn_volume
#print axioms pose_volume_of_haar
