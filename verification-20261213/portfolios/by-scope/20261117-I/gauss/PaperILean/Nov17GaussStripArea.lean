import PaperILean.Nov17GaussWidthScalar
import PaperILean.SignedPlanarStripArea
import Mathlib.MeasureTheory.Group.Prod

/-! Push the actual prepared native subset to the corresponding physical
Gauss strip. The signed coordinate change and longitudinal shear preserve
Lebesgue area for every measurable subset. -/

noncomputable section
namespace PaperI.GaussWidths
open Set MeasureTheory
open scoped ENNReal

private theorem planarShearSub_measurePreserving (Γ : ℝ→ℝ) (hΓ : Measurable Γ) :
    MeasurePreserving (fun u : ℝ × ℝ => (u.1,u.2-Γ u.1)) := by
  let f := fun u : ℝ × ℝ => (u.1,u.2-Γ u.1)
  have hf : Measurable f := measurable_fst.prodMk
    (measurable_snd.sub (hΓ.comp measurable_fst))
  refine ⟨hf,Measure.ext (fun U hU => ?_)⟩
  rw [Measure.map_apply hf hU]
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)) (f ⁻¹' U) =
    ((volume : Measure ℝ).prod (volume : Measure ℝ)) U
  rw [Measure.prod_apply (hf hU), Measure.prod_apply hU]
  apply lintegral_congr
  intro x
  let S : Set ℝ := (fun y => (x,y)) ⁻¹' U
  have hS : MeasurableSet S := (measurable_const.prodMk measurable_id) hU
  change volume ((fun y : ℝ => y-Γ x) ⁻¹' S) = volume S
  have htr := measurePreserving_add_right (volume : Measure ℝ) (-Γ x)
  simpa only [sub_eq_add_neg] using htr.measure_preimage hS.nullMeasurableSet

def nativeGaussStripCoordinates (dir : Fin 4) (Γ : ℝ→ℝ)
    (p : WithLp 2 (Fin 2→ℝ)) : ℝ × ℝ :=
  let xy := signedPlanarCoordinates (planarDirectionI dir) (planarDirectionSign dir) p
  (xy.2-Γ xy.1,xy.1)

theorem nativeGaussStripCoordinates_measurePreserving (dir : Fin 4) (Γ : ℝ→ℝ)
    (hΓ : Measurable Γ) : MeasurePreserving (nativeGaussStripCoordinates dir Γ) := by
  have hsign : planarDirectionSign dir=1 ∨ planarDirectionSign dir= -1 := by
    fin_cases dir <;> simp [planarDirectionSign]
  exact Measure.measurePreserving_swap.comp ((planarShearSub_measurePreserving Γ hΓ).comp
    (signedPlanarCoordinates_measurePreserving _ _ hsign))

theorem nativeGaussStripCoordinates_injective (dir : Fin 4) (Γ : ℝ→ℝ) :
    Function.Injective (nativeGaussStripCoordinates dir Γ) := by
  have hsign : planarDirectionSign dir=1 ∨ planarDirectionSign dir= -1 := by
    fin_cases dir <;> simp [planarDirectionSign]
  intro a b h
  let f := signedPlanarCoordinates (planarDirectionI dir) (planarDirectionSign dir)
  apply signedPlanarCoordinates_injective _ _ hsign
  have h₁ : (f a).1=(f b).1 := congrArg Prod.snd h
  have h₂ : (f a).2-Γ (f a).1=(f b).2-Γ (f b).1 := congrArg Prod.fst h
  rw [h₁] at h₂
  exact Prod.ext h₁ (sub_left_inj.mp h₂)

theorem nativeGaussStripCoordinates_readout (dir : Fin 4) (Γ : ℝ→ℝ) (u : ℝ × ℝ) :
    nativeGaussStripCoordinates dir Γ
      ((WithLp.equiv 2 (Fin 2→ℝ)).symm (signedGaussStripReadout dir Γ u)) = u := by
  have hsign : planarDirectionSign dir=1 ∨ planarDirectionSign dir= -1 := by
    fin_cases dir <;> simp [planarDirectionSign]
  change nativeGaussStripCoordinates dir Γ
    (signedPlanarStripPoint (planarDirectionI dir) (planarDirectionSign dir) Γ u.2 u.1) = _
  unfold nativeGaussStripCoordinates
  rw [signedPlanarCoordinates_stripPoint _ _ hsign]
  simp

theorem nativeGaussStripCoordinates_preimage (dir : Fin 4) (Γ : ℝ→ℝ)
    (U : Set (ℝ × ℝ)) :
    nativeGaussStripCoordinates dir Γ ⁻¹' U =
      (fun u => (WithLp.equiv 2 (Fin 2→ℝ)).symm (signedGaussStripReadout dir Γ u)) '' U := by
  ext z
  constructor
  · intro hz
    refine ⟨nativeGaussStripCoordinates dir Γ z,hz,?_⟩
    exact nativeGaussStripCoordinates_injective dir Γ (nativeGaussStripCoordinates_readout dir Γ _)
  · rintro ⟨u,hu,huz⟩
    rw [← huz]
    change nativeGaussStripCoordinates dir Γ
      ((WithLp.equiv 2 (Fin 2→ℝ)).symm (signedGaussStripReadout dir Γ u)) ∈ U
    rwa [nativeGaussStripCoordinates_readout]

/-- Any native measurable prepared subset with at most half the rectangle
lost has the same measurable area in the actual closed physical strip. -/
theorem physical_gauss_strip_prepared_area
    (dir : Fin 4) (Γ : ℝ→ℝ) (hΓ : Measurable Γ)
    (w y0 y1 : ℝ) (hw : 0<w) (hy : y0<y1)
    (U : Set (ℝ × ℝ)) (hU : MeasurableSet U)
    (hSub : U ⊆ Ioo (-w) w ×ˢ Ioo y0 y1)
    (hBad : volume ((Ioo (-w) w ×ˢ Ioo y0 y1) \ U) ≤
      ENNReal.ofReal ((1/2 : ℝ)*(w-(-w))*(y1-y0))) :
    let E := nativeGaussStripCoordinates dir Γ ⁻¹' U
    MeasurableSet E ∧ E ⊆ signedPlanarStrip (planarDirectionI dir) (planarDirectionSign dir) Γ (Icc y0 y1) w ∧
      volume E = volume U ∧ ENNReal.ofReal (w*(y1-y0)) ≤ volume E := by
  intro E
  have hp := nativeGaussStripCoordinates_measurePreserving dir Γ hΓ
  have hEq : volume E=volume U := hp.measure_preimage hU.nullMeasurableSet
  refine ⟨hp.measurable hU,?_,hEq,?_⟩
  · change nativeGaussStripCoordinates dir Γ ⁻¹' U ⊆ _
    rw [nativeGaussStripCoordinates_preimage]
    rintro z ⟨u,hu,rfl⟩
    have hd := hSub hu
    exact ⟨u.2,Ioo_subset_Icc_self hd.2,u.1,abs_le.mpr ⟨hd.1.1.le,hd.1.2.le⟩,rfl⟩
  · rw [hEq]
    have hBad' : volume ((Ioo (-w) w ×ˢ Ioo y0 y1) \ U) ≤ ENNReal.ofReal (w*(y1-y0)) := by
      convert hBad using 2
      ring
    have hrect : volume (Ioo (-w) w ×ˢ Ioo y0 y1) =
      ENNReal.ofReal (w*(y1-y0)) + ENNReal.ofReal (w*(y1-y0)) := by
      have hA : 0 ≤ w*(y1-y0) := mul_nonneg hw.le (sub_pos.mpr hy).le
      change ((volume : Measure ℝ).prod (volume : Measure ℝ)) _ = _
      rw [Measure.prod_prod,Real.volume_Ioo,Real.volume_Ioo,
        ← ENNReal.ofReal_mul (by linarith : 0≤w-(-w)),← ENNReal.ofReal_add hA hA]
      congr 1
      ring
    have hsplit := measure_diff_add_inter (μ := (volume : Measure (ℝ × ℝ))) (Ioo (-w) w ×ˢ Ioo y0 y1) hU
    rw [inter_eq_right.mpr hSub] at hsplit
    have hsum : ENNReal.ofReal (w*(y1-y0)) + ENNReal.ofReal (w*(y1-y0)) ≤
        ENNReal.ofReal (w*(y1-y0)) + volume U := by
      rw [← hrect]
      exact hsplit.symm.le.trans (add_le_add_right hBad' _)
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hsum

end PaperI.GaussWidths
