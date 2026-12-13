import PaperILean.OrderMHaarDensity
import PaperILean.OrderMHaarFibers
import PaperILean.OrderMIncidenceWeightBound

/-! Endpoint and coefficient fiber integration. The good point measure is in the
physical null coordinates and in the genuine Gauss coordinates for its chart. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PaperI.OrderMIncidence

open OrderMSlice NormalFibers OriginalHaarWindowMeasures

private def reorder {k : ℕ} (r : Fin 4 ↪ MonomialIndex k) :
    Parameters r ≃ᵐ FreeCoordinates r × (Center × FrameSpace) :=
  MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm)

private theorem reorder_preserves {k : ℕ} (r : Fin 4 ↪ MonomialIndex k) :
    MeasurePreserving (reorder r) := by
  have hp := measurePreserving_prodAssoc (volume : Measure (FreeCoordinates r))
    (volume : Measure FrameSpace) (volume : Measure Center)
  have hs := (MeasurePreserving.id (volume : Measure (FreeCoordinates r))).prod
    (Measure.measurePreserving_swap (μ := (volume : Measure FrameSpace))
      (ν := (volume : Measure Center)))
  exact hs.comp hp

/-- Tonelli on the literal coordinate product, with the window estimate imposed on
the actual inner frame variable and common bounds in the other two factors. -/
theorem parameter_measure_le {k : ℕ} (r : Fin 4 ↪ MonomialIndex k)
    (S : Set (Parameters r)) (hS : MeasurableSet S)
    (A : Set (FreeCoordinates r)) (hA : MeasurableSet A)
    (V : Set Center) (hV : MeasurableSet V)
    (HC : ℝ≥0∞)
    (hfree : ∀ p ∈ S, p.1.1 ∈ A)
    (hend : ∀ p ∈ S, p.2 ∈ V)
    (hHaar : ∀ u ∈ A, ∀ v ∈ V,
      (volume : Measure FrameSpace) {w | ((u, w), v) ∈ S} ≤ HC) :
    volume S ≤ volume A * volume V * HC := by
  let e := reorder r
  let D := e '' S
  have hmD : MeasurableSet D := e.measurableSet_image.mpr hS
  have hpre : e ⁻¹' D = S := e.injective.preimage_image _
  have he : volume D = (volume : Measure (Parameters r)) S :=
    (reorder_preserves r).measure_preimage hmD.nullMeasurableSet |>.symm.trans (congrArg volume hpre)
  rw [← he]
  change ((volume : Measure (FreeCoordinates r)).prod (volume : Measure (Center × FrameSpace))) D ≤ _
  rw [Measure.prod_apply hmD]
  have houter : ∀ u : FreeCoordinates r, (volume : Measure (Center × FrameSpace))
      ((Prod.mk u) ⁻¹' D) ≤ A.indicator (fun _ => volume V * HC) u := by
    intro u
    by_cases hu : u ∈ A
    · rw [Set.indicator_of_mem hu]
      change ((volume : Measure Center).prod (volume : Measure FrameSpace)) ((Prod.mk u) ⁻¹' D) ≤ _
      rw [Measure.prod_apply (measurable_prodMk_left hmD)]
      have hh : ∀ v : Center, (volume : Measure FrameSpace)
          ((Prod.mk v) ⁻¹' ((Prod.mk u) ⁻¹' D)) ≤ V.indicator (fun _ => HC) v := by
        intro v
        have hsec : (Prod.mk v) ⁻¹' ((Prod.mk u) ⁻¹' D) =
            {w | ((u, w), v) ∈ S} := by
          ext w
          change e ((u, w), v) ∈ e '' S ↔ ((u, w), v) ∈ S
          exact e.injective.mem_set_image
        rw [hsec]
        by_cases hv : v ∈ V
        · rw [Set.indicator_of_mem hv]
          exact hHaar u hu v hv
        · rw [Set.indicator_of_not_mem hv]
          have hz : {w | ((u, w), v) ∈ S} = ∅ := by
            apply Set.eq_empty_iff_forall_not_mem.mpr
            intro w hw
            exact hv (hend ((u, w), v) hw)
          rw [hz, measure_empty]
      exact (lintegral_mono hh).trans_eq
        ((lintegral_indicator_const hV HC).trans (mul_comm _ _))
    · rw [Set.indicator_of_not_mem hu]
      have hz : (Prod.mk u) ⁻¹' D = ∅ := by
        apply Set.eq_empty_iff_forall_not_mem.mpr
        rintro ⟨v,w⟩ hw
        have hp : ((u, w), v) ∈ S := (e.injective.mem_set_image).mp hw
        exact hu (hfree _ hp)
      rw [hz, measure_empty]
  exact (lintegral_mono houter).trans_eq
    ((lintegral_indicator_const hA _).trans (by ac_rfl))

/-- Lower good area in physical endpoint variables gives a lower bound on the joint event. -/
theorem good_endpoint_lower {k : ℕ} (E : Set (CoefficientSpace k)) (hE : MeasurableSet E)
    (G : Set (PhysicalCoordinates k)) (hG : MeasurableSet G)
    (a₀ : ℝ≥0∞)
    (hgood : ∀ F ∈ E, a₀ ≤ (volume : Measure Center) {v | (F,v) ∈ G}) :
    a₀ * volume E ≤ volume G := by
  change a₀ * volume E ≤ ((volume : Measure (CoefficientSpace k)).prod (volume : Measure Center)) G
  rw [Measure.prod_apply hG, ← lintegral_indicator_const hE a₀]
  apply lintegral_mono
  intro F
  by_cases hF : F ∈ E
  · rw [Set.indicator_of_mem hF]
    exact hgood F hF
  · rw [Set.indicator_of_not_mem hF]
    exact zero_le _

theorem weight_integral_le {k m : ℕ} (chart : Chart) (hm : 2 ≤ m) (hk : m + 1 ≤ k)
    (S : Set (Parameters (rowIndex chart hm hk))) (hS : MeasurableSet S)
    (B : ℝ) (hB : 0 ≤ B)
    (hbounded : ∀ p ∈ S, coefficientEuclideanNorm (zeroNormal _ p.1.1) ≤ B)
    (hgraph : ∀ p ∈ S, RegularGraph chart m (zeroNormal _ p.1.1)) :
    (∫⁻ p in S, coefficientWeight chart m (zeroNormal _ p.1.1)) ≤
      ENNReal.ofReal (4 * (k.factorial : ℝ) ^ 4 * B ^ 4) * volume S := by
  rw [← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hS] with p hp
  obtain ⟨_, _, _, _, _, hκ, _⟩ := hgraph p hp
  exact coefficientWeight_le chart hk _ B hB (hbounded p hp) hκ

/-- Common quantitative volume estimate once the actual Haar measure bound has been evaluated. -/
theorem estimate_from_literal_fibers {k m : ℕ} (chart : Chart) (hm : 2 ≤ m) (hk : m + 1 ≤ k)
    (S : Set (Parameters (rowIndex chart hm hk))) (hS : MeasurableSet S)
    (A : Set (FreeCoordinates (rowIndex chart hm hk))) (hA : MeasurableSet A)
    (V : Set Center) (hV : MeasurableSet V)
    (E : Set (CoefficientSpace k)) (hE : MeasurableSet E)
    (G : Set (PhysicalCoordinates k)) (hG : MeasurableSet G)
    (a₀ : ℝ≥0∞) (ha₀ : a₀ ≠ 0) (haTop : a₀ ≠ ∞)
    (hgood : ∀ F ∈ E, a₀ ≤ (volume : Measure Center) {v | (F,v) ∈ G})
    (hCover : G ⊆ haarIncidence chart (rowIndex chart hm hk) '' S)
    (hfree : ∀ p ∈ S, p.1.1 ∈ A) (hend : ∀ p ∈ S, p.2 ∈ V)
    (B : ℝ) (hB : 0 ≤ B)
    (hbounded : ∀ p ∈ S, coefficientEuclideanNorm (zeroNormal _ p.1.1) ≤ B)
    (hgraph : ∀ p ∈ S, RegularGraph chart m (zeroNormal _ p.1.1))
    (HC : ℝ≥0∞)
    (hHaar : ∀ u ∈ A, ∀ v ∈ V,
      (volume : Measure FrameSpace) {w | ((u, w), v) ∈ S} ≤ HC)
    (T : FreeCoordinates (rowIndex chart hm hk) → FreeCoordinates (rowIndex chart hm hk))
    (Q : Set (FreeCoordinates (rowIndex chart hm hk))) (hQ : MeasurableSet Q)
    (himage : T '' A ⊆ Q) (hD : ∀ u ∈ A, ContDiffAt ℝ 1 T u)
    (δ : ℝ) (hδ : 0 < δ) (hdet : ∀ u ∈ A, δ ≤ |(fderiv ℝ T u).det|)
    (M : ℕ) (hM : ∀ y, (A ∩ T ⁻¹' {y}).encard ≤ M)
    (A_cand : ℝ≥0∞) (hCand : volume V ≤ A_cand) :
    volume E ≤ ENNReal.ofReal (4 * (k.factorial : ℝ) ^ 4 * B ^ 4) * HC * M *
      ENNReal.ofReal δ⁻¹ * volume Q * (A_cand / a₀) := by
  let r := rowIndex chart hm hk
  let D := ENNReal.ofReal (4 * (k.factorial : ℝ) ^ 4 * B ^ 4)
  have hA' := measure_preimage_le_of_det_and_multiplicity volume hA hQ himage hD hδ hdet M hM
  have hS' := parameter_measure_le r S hS A hA V hV HC hfree hend hHaar
  have hE' : a₀ * volume E ≤ D * (ENNReal.ofReal δ⁻¹ * ↑M * volume Q * A_cand * HC) := by
    calc
      _ ≤ volume G := good_endpoint_lower E hE G hG a₀ hgood
      _ ≤ volume (haarIncidence chart r '' S) := measure_mono hCover
      _ ≤ ∫⁻ p in S, coefficientWeight chart m (zeroNormal r p.1.1) :=
        haar_image_measure_le chart hm hk S hS hgraph
      _ ≤ D * volume S := weight_integral_le chart hm hk S hS B hB hbounded hgraph
      _ ≤ _ := by
        gcongr
        exact (hS').trans (by gcongr)
  have hout : volume E ≤ D * (ENNReal.ofReal δ⁻¹ * ↑M * volume Q * A_cand * HC) / a₀ :=
    (ENNReal.le_div_iff_mul_le (Or.inl ha₀) (Or.inl haTop)).2
      ((mul_comm (volume E) a₀).le.trans hE')
  simpa [D, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hout

end PaperI.OrderMIncidence
