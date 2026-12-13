import PaperILean.OrderMParameterizedShear
import PaperILean.OriginalWideRibbonIncidenceTags

noncomputable section

namespace PaperI.CollarH3

open Set MeasureTheory OrderMIncidence OrderMSlice OriginalHaarWindowMeasures WideRibbon
open scoped ENNReal

/-- A common physical good area is used once, across the union of all rounded
tags. The fiber of each jointly measurable free domain is taken at the actual
endpoint shear. No regularity of the tag chosen at a good point is required. -/
theorem finite_shear_incidence {ι : Type} [Fintype ι] {k m : ℕ} (hm : 2 ≤ m) (hk : m+1 ≤ k)
    (E : Set (CoefficientSpace k)) (G : Set (PhysicalCoordinates k))
    (a₀ : ℝ≥0∞) (ha₀ : a₀ ≠ 0) (haTop : a₀ ≠ ∞)
    (hgood : ∀ F ∈ E, a₀ ≤ (volume : Measure Center) {v | (F,v) ∈ G})
    (I : Set ℝ) (hI : MeasurableSet I) (V : Set Center) (hV : MeasurableSet V)
    (W : Set (CoefficientSpace k)) (hW : MeasurableSet W)
    (A : ι → Set (ℝ × FreeCoordinates (rowIndex .null hm hk)))
    (hA : ∀ i, MeasurableSet (A i)) (Cfree Chair : ℝ≥0∞)
    (hfree : ∀ i t, t ∈ I → volume ((Prod.mk t) ⁻¹' A i) ≤ Cfree)
    (hHaar : ∀ J g₀, subgroupHaar .H3 (orbitCosetWindow .H3 W J g₀ false) ≤ Chair)
    (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ i t u, t ∈ I → (t,u) ∈ A i →
      coefficientEuclideanNorm (zeroNormal _ u) ≤ B)
    (hgraph : ∀ i t u, t ∈ I → (t,u) ∈ A i → RegularGraph .null m (zeroNormal _ u))
    (hmatch : ∀ q ∈ G, ∃ g : Fin 6 → ℝ, q.2 = ![g 4,g 5] ∧
      (∀ j, originalUpperCoefficientPullback q.1 g (rowIndex .null hm hk j) = 0) ∧
      g 3 ∈ I ∧ (endpointHaarPair g).2 ∈ V ∧ q.1 ∈ W ∧
      ∃ i, (g 3,(splitCoefficients _ (originalUpperCoefficientPullback q.1 g)).1) ∈ A i) :
    volume E ≤ (Fintype.card ι : ℝ≥0∞) *
      ((ENNReal.ofReal (4 * (k.factorial : ℝ)^4 * B^4) *
        (volume I * Cfree * volume V * Chair)) / a₀) := by
  let r := rowIndex .null hm hk
  let S (i : ι) : Set (Parameters r) := {p | p.1.2 3 ∈ I ∧
    (p.1.2 3,p.1.1) ∈ A i ∧ p.2 ∈ V ∧ (haarIncidence .null r p).1 ∈ W}
  have hInc : Measurable (haarIncidence .null r) := by
    rw [haarIncidence_eq_comp]
    exact (smooth_incidenceMap .null r).continuous.measurable.comp
      (smooth_haarChange .null r).continuous.measurable
  have ht : Measurable (fun p : Parameters r => p.1.2 3) :=
    (measurable_pi_apply 3).comp measurable_fst.snd
  have hS (i : ι) : MeasurableSet (S i) :=
    (ht hI).inter (((ht.prodMk measurable_fst.fst) (hA i)).inter
      ((measurable_snd hV).inter (hInc.fst hW)))
  have hG : G ⊆ ⋃ i, haarIncidence .null r '' S i := by
    intro q hq
    obtain ⟨g,hp,hr,hd,hv,hw,i,hi⟩ := hmatch q hq
    let p := originalWideIncidenceParameter r q g
    have hpq := selectedFrame_reconstruction .null r q p
      (originalWideIncidenceParameter_selected r q g hp hr)
    refine Set.mem_iUnion.mpr ⟨i,p,?_,hpq⟩
    change p.1.2 3 ∈ I ∧ (p.1.2 3,p.1.1) ∈ A i ∧ p.2 ∈ V ∧ (haarIncidence .null r p).1 ∈ W
    exact ⟨hd,hi,hv,hpq ▸ hw⟩
  apply fixed_tag_coefficient_volume_outer E G a₀ ha₀ haTop hgood _ hG
  intro i
  have hreg : ∀ p ∈ S i, RegularGraph .null m (zeroNormal r p.1.1) :=
    fun p h => hgraph i _ _ h.1 h.2.1
  have hb : ∀ p ∈ S i, coefficientEuclideanNorm (zeroNormal r p.1.1) ≤ B :=
    fun p h => hbound i _ _ h.1 h.2.1
  have hvol := parameterized_shear_measure_le r (S i) (hS i)
    (fun t => (Prod.mk t) ⁻¹' A i) V hV W hW I hI Chair Cfree
    (fun _ _ => measurable_prodMk_left (hA i)) (hfree i)
    (fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩) (fun _ h => h.2.2.2) hHaar
  exact (haar_image_measure_le .null hm hk _ (hS i) hreg).trans
    ((weight_integral_le .null hm hk _ (hS i) B hB hb hreg).trans (mul_le_mul_left' hvol _))

end PaperI.CollarH3
