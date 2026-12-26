import PaperILean.CoefficientChange
import PaperILean.GeneralAffineCharacter

/-! II5170. Coefficient events can be arbitrary sets. Take their measurable
outer hull *before* pulling them back in the original fixed frame. -/
noncomputable section
open scoped ENNReal
open PaperI MeasureTheory
namespace PaperII.RateSix

theorem original_anchor (k : ℕ) (c : PhysicalSpace) (B : Matrix (Fin 3) (Fin 3) ℝ)
    (hB : B.det ≠ 0) (E : Set (CoefficientSpace k)) {Z : ℝ}
    (h : coefficientMeasure k E ≤ ENNReal.ofReal Z) :
    coefficientMeasure k ((affineCoefficientMap k c B) ⁻¹' E) ≤
      ENNReal.ofReal (|B.det|^(-(chi k : ℝ)) * Z) := by
  let μ := coefficientMeasure k
  let L := affineCoefficientMap k c B
  have hL : Measurable L := L.continuous_of_finiteDimensional.measurable
  have hm : Measure.map L μ = ENNReal.ofReal (|B.det| ^ (-(chi k : ℝ))) • μ := by
    unfold μ L
    rw [map_affineCoefficientMeasure k c B hB, affineCoefficientMap_abs_det]
    rw [Real.rpow_neg (abs_nonneg _) _, Real.rpow_natCast]
  calc
    _ ≤ μ (L ⁻¹' toMeasurable μ E) :=
      measure_mono (Set.preimage_mono (subset_toMeasurable μ E))
    _ = ENNReal.ofReal (|B.det|^(-(chi k : ℝ))) * μ E := by
      rw [← Measure.map_apply hL (measurableSet_toMeasurable _ _),hm,
        Measure.smul_apply,measure_toMeasurable,smul_eq_mul]
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]
      exact mul_le_mul_left' h _

theorem original_anchor_subset (k : ℕ) (c : PhysicalSpace) (B : Matrix (Fin 3) (Fin 3) ℝ)
    (hB : B.det ≠ 0) (E : Set (CoefficientSpace k)) {Z : ℝ}
    (h : coefficientMeasure k E ≤ ENNReal.ofReal Z) {X : Set (CoefficientSpace k)}
    (hs : ∀ F ∈ X, affineCoefficientMap k c B F ∈ E) :
    coefficientMeasure k X ≤ ENNReal.ofReal (|B.det|^(-(chi k : ℝ)) * Z) :=
  le_trans (measure_mono (fun _ hx => hs _ hx)) (original_anchor k c B hB E h)

#print axioms original_anchor
#print axioms original_anchor_subset
end PaperII.RateSix
