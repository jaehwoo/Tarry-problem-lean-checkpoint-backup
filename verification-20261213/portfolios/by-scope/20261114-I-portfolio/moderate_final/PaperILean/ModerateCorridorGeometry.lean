import PaperILean.CorridorBandPackingBounds
import PaperILean.CorridorDyadicIndices
import PaperILean.PaperIIEndpointRangesWhole

/-! The actual ribbon, assigned dyadic scales, and fixed-frame coordinates for I1151–1195. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace PaperI.ModerateCorridor
open PaperI.BoundedCharacteristic PaperI.CorridorBands

/-- The manuscript's geometric long scale before dyadic rounding. -/
def geomLength (w H h : ℝ) : ℝ := max w (max H (h*H))

def geomWidth (w H h : ℝ) : ℝ := w*H / geomLength w H h

theorem geometric_scales {w H h A τ : ℝ} (hA : 1 ≤ A) (hτ : A ≤ τ)
    (hw : τ/A ≤ w) (hH : τ/A ≤ H) (hh : h ≤ A*w/τ) :
    let L := geomLength w H h
    let W := geomWidth w H h
    1 ≤ W ∧ W ≤ L ∧ τ/A ≤ W ∧ L*W = w*H := by
  dsimp only
  have hApos : 0 < A := by linarith
  have hτpos : 0 < τ := by linarith
  have hs : 1 ≤ τ/A := (le_div_iff₀ hApos).2 (by simpa using hτ)
  have hwpos : 0 < w := by linarith [hs.trans hw]
  have hHpos : 0 < H := by linarith [hs.trans hH]
  let L := geomLength w H h
  have hwL : w ≤ L := le_max_left _ _
  have hHL : H ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hLpos : 0 < L := hwpos.trans_le hwL
  have hu : L ≤ A*w*H/τ := by
    apply max_le
    · apply (le_div_iff₀ hτpos).2
      have hh' := mul_le_mul_of_nonneg_left ((div_le_iff₀ hApos).1 hH) hwpos.le
      nlinarith only [hh']
    · apply max_le
      · apply (le_div_iff₀ hτpos).2
        have hh' := mul_le_mul_of_nonneg_left ((div_le_iff₀ hApos).1 hw) hHpos.le
        nlinarith only [hh']
      · convert mul_le_mul_of_nonneg_right hh hHpos.le using 1
        ring
  have hwlo : τ/A ≤ geomWidth w H h := by
    unfold geomWidth
    apply (le_div_iff₀ hLpos).2
    calc
      τ/A*L ≤ (τ/A)*(A*w*H/τ) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = w*H := by field_simp; ring
  refine ⟨hs.trans hwlo, ?_, hwlo, ?_⟩
  · unfold geomWidth
    exact (div_le_iff₀ hLpos).2 (mul_le_mul hwL hHL hHpos.le hLpos.le)
  · unfold geomWidth
    field_simp

/-- A monotone rounding rule at base two gives the assigned ordering even at equal widths. -/
theorem dyadic_scales {w H h A τ : ℝ} (hA : 1 ≤ A) (hτ : A ≤ τ)
    (hw : τ/A ≤ w) (hH : τ/A ≤ H) (hh : h ≤ A*w/τ) :
    ∃ p q : ℕ, let L : ℝ := 2^p; let W : ℝ := 2^q;
      1 ≤ W ∧ W ≤ L ∧ dyadicWindow 1 (geomLength w H h) p ∧
        dyadicWindow 1 (geomWidth w H h) q ∧ L*W ≤ w*H ∧ w*H < 4*(L*W) := by
  obtain ⟨hW,hWL,_,hprod⟩ := geometric_scales hA hτ hw hH hh
  obtain ⟨p,hp⟩ := dyadicWindow_exists (by norm_num : (0:ℝ) < 1) (hW.trans hWL)
  obtain ⟨q,hq⟩ := dyadicWindow_exists (by norm_num : (0:ℝ) < 1) hW
  have hp₀ : (2:ℝ)^p ≤ geomLength w H h := by simpa [dyadicWindow] using hp.1
  have hp₁ : geomLength w H h < 2*(2:ℝ)^p := by simpa [pow_succ,mul_comm] using hp.2
  have hq₀ : (2:ℝ)^q ≤ geomWidth w H h := by simpa [dyadicWindow] using hq.1
  have hq₁ : geomWidth w H h < 2*(2:ℝ)^q := by simpa [pow_succ,mul_comm] using hq.2
  have hqp : q ≤ p := by
    by_contra! hn
    have hpq : (2:ℝ)^(p+1) ≤ 2^q := pow_le_pow_right₀ (by norm_num) (by omega)
    have hp₂ : geomLength w H h < (2:ℝ)^(p+1) := by simpa only [one_mul] using hp.2
    exact (not_lt_of_ge (hpq.trans (hq₀.trans hWL))) hp₂
  refine ⟨p,q,one_le_pow₀ (by norm_num),pow_le_pow_right₀ (by norm_num) hqp,hp,hq,?_,?_⟩
  · rw [← hprod]
    exact mul_le_mul hp₀ hq₀ (by positivity) ((by norm_num : (0:ℝ) ≤ 2^p).trans hp₀)
  · rw [← hprod]
    have ht := mul_lt_mul_of_pos_left hq₁ (show 0 < geomLength w H h by linarith)
    have ht' := mul_lt_mul_of_pos_right hp₁ (by positivity : 0 < 2*(2:ℝ)^q)
    exact ht.trans (ht'.trans_le (by ring_nf; exact le_rfl))

/-- The actual central rectangle and its actual graph shear. -/
def ribbonParams (a b R : ℝ) : Set Plane := Ioo a b ×ˢ Ioo (-R) R

def point (Γ : ℝ → ℝ) (q : Plane) : Plane := (Γ q.1 + q.2,q.1)

def ribbon (Γ : ℝ → ℝ) (a b R : ℝ) : Set Plane := point Γ '' ribbonParams a b R

theorem ribbon_contained {a b R : ℝ} {l r : ℝ → ℝ}
    (hR : ∀ z ∈ Ioo a b, R ≤ corridorWidth l r z) :
    ribbon (corridorMid l r) a b R ⊆ graphCorridor a b l r := by
  rintro p ⟨q,hq,rfl⟩
  refine ⟨hq.1,?_,?_⟩
  have h := hR q.1 hq.1
  simp only [corridorWidth] at h
  have hL := hq.2.1
  · change l q.1 < (l q.1+r q.1)/2+q.2
    linarith
  · have h := hR q.1 hq.1
    simp only [corridorWidth] at h
    have hU := hq.2.2
    change (l q.1+r q.1)/2+q.2 < r q.1
    linarith

private def extendedSeed (Γ : ℝ → ℝ) (a b : ℝ) (s : ℝ) :=
  Set.indicator (Ioo a b) Γ s

private theorem extendedSeed_measurable {Γ : ℝ → ℝ} {a b : ℝ}
    (hΓ : ContinuousOn Γ (Ioo a b)) : Measurable (extendedSeed Γ a b) := by
  classical
  have h : extendedSeed Γ a b = (Ioo a b).piecewise Γ (fun _ => 0) := by
    funext z
    by_cases hz : z ∈ Ioo a b
    · simp [extendedSeed, hz]
    · simp [extendedSeed, hz]
  rw [h]
  exact hΓ.measurable_piecewise continuous_const.continuousOn measurableSet_Ioo

private def shearEquiv (Γ : ℝ → ℝ) (hΓ : Measurable Γ) : Plane ≃ᵐ Plane where
  toFun q := (q.1,Γ q.1 + q.2)
  invFun q := (q.1,q.2 - Γ q.1)
  left_inv q := Prod.ext rfl (by change Γ q.1 + q.2 - Γ q.1 = q.2; ring)
  right_inv q := Prod.ext rfl (by change Γ q.1 + (q.2 - Γ q.1) = q.2; ring)
  measurable_toFun := measurable_fst.prodMk ((hΓ.comp measurable_fst).add measurable_snd)
  measurable_invFun := measurable_fst.prodMk (measurable_snd.sub (hΓ.comp measurable_fst))

private theorem shear_volume (Γ : ℝ → ℝ) (hΓ : Measurable Γ) :
    MeasurePreserving (shearEquiv Γ hΓ) volume volume := by
  refine ⟨(shearEquiv Γ hΓ).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (shearEquiv Γ hΓ).measurable hs, Measure.volume_eq_prod,
    Measure.prod_apply ((shearEquiv Γ hΓ).measurable hs), Measure.prod_apply hs]
  apply lintegral_congr
  intro x
  exact (measurePreserving_add_left (volume : Measure ℝ) (Γ x)).measure_preimage
    (measurable_prodMk_left hs).nullMeasurableSet

/-- The physical area is preserved for measurable prepared subregions of the given rectangle. -/
theorem ribbon_image_area {Γ : ℝ → ℝ} {a b R : ℝ}
    (hΓ : ContinuousOn Γ (Ioo a b)) {G : Set Plane} (hG : MeasurableSet G)
    (hGR : G ⊆ ribbonParams a b R) :
    MeasurableSet (point Γ '' G) ∧ volume (point Γ '' G) = volume G := by
  let Ψ := (shearEquiv (extendedSeed Γ a b) (extendedSeed_measurable hΓ)).trans
    (MeasurableEquiv.prodComm : Plane ≃ᵐ Plane)
  have hswap : MeasurePreserving (Prod.swap : Plane → Plane) volume volume := by
    simpa only [Measure.volume_eq_prod] using
      (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))
  have hΨ : MeasurePreserving Ψ volume volume := hswap.comp (shear_volume _ _)
  have hEq : Ψ '' G = point Γ '' G := by
    apply Set.image_congr
    intro q hq
    have hx : q.1 ∈ Ioo a b := (hGR hq).1
    change (extendedSeed Γ a b q.1 + q.2,q.1) = (Γ q.1 + q.2,q.1)
    rw [extendedSeed,Set.indicator_of_mem hx]
  rw [← hEq]
  have hm := Ψ.measurableEmbedding.measurableSet_image.mpr hG
  refine ⟨hm,?_⟩
  rw [← hΨ.measure_preimage hm.nullMeasurableSet, Set.preimage_image_eq _ Ψ.injective]

theorem ribbon_area {Γ : ℝ → ℝ} {a b R : ℝ} (hΓ : ContinuousOn Γ (Ioo a b))
    (hR : 0 ≤ R) : MeasurableSet (ribbon Γ a b R) ∧
      volume (ribbon Γ a b R) = ENNReal.ofReal (2*R*(b-a)) := by
  have h := ribbon_image_area hΓ (measurableSet_Ioo.prod measurableSet_Ioo) (Subset.rfl :
    ribbonParams a b R ⊆ ribbonParams a b R)
  refine ⟨h.1,h.2.trans ?_⟩
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_mul' (by linarith : 0 ≤ R - -R)]
  congr 1
  ring

end PaperI.ModerateCorridor
