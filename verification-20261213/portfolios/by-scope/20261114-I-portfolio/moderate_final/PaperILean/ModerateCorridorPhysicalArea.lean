import PaperILean.ModerateCorridorFrame

/-! The original fixed-frame `(e,f)` coordinates preserve the denominator
area entering the point factor. The numerator uses joint `(η,f)` coordinates. -/
noncomputable section
open Set MeasureTheory
namespace PaperI.ModerateCorridor
open PaperI.BoundedCharacteristic PaperII.EndpointRangesWhole

def physicalFixedProjection (fixed : Fin 6 → ℝ) (c d : Plane → ℝ) (q : Plane) : Plane :=
  (fixedEndpointFrame fixed c d q 4, fixedEndpointFrame fixed c d q 5)

/-- The ordinary area of any measurable prepared set is the same in physical
coordinates of its original fixed frame. -/
theorem physical_fixed_area (fixed : Fin 6 → ℝ) (c d : Plane → ℝ) {G : Set Plane}
    (hG : MeasurableSet G) :
    MeasurableSet (physicalFixedProjection fixed c d '' G) ∧
    volume (physicalFixedProjection fixed c d '' G) = volume G := by
  let p₀ : Plane := (0,0)
  let k := fixedEndpointFrame fixed c d p₀
  let ζ : ℝ := k 3-d p₀
  let φ : Plane ≃ᵐ Plane :=
    { toFun := fun q => (q.1+ζ*q.2+k 4,q.2+k 5)
      invFun := fun q => (q.1-ζ*(q.2-k 5)-k 4,q.2-k 5)
      left_inv := fun q => Prod.ext (by dsimp; ring) (by dsimp; ring)
      right_inv := fun q => Prod.ext (by dsimp; ring) (by dsimp; ring)
      measurable_toFun := (measurable_fst.add (measurable_const.mul measurable_snd) |>.add measurable_const).prodMk
        (measurable_snd.add measurable_const)
      measurable_invFun := (measurable_fst.sub (measurable_const.mul (measurable_snd.sub measurable_const)) |>.sub
        measurable_const).prodMk (measurable_snd.sub measurable_const) }
  have hEq : physicalFixedProjection fixed c d = φ := by
    funext q
    have hq := frame_coordinates fixed p₀ q (c := c) (d := d)
    dsimp only at hq
    unfold physicalFixedProjection
    apply Prod.ext
    · change fixedEndpointFrame fixed c d q 4 = q.1+ζ*q.2+k 4
      rw [hq.2.2]
      dsimp [ζ,k,p₀]
      ring
    · change fixedEndpointFrame fixed c d q 5 = q.2+k 5
      rw [hq.1]
      simp [k,p₀]
  let μ : Measure Plane := volume
  have hswap : MeasurePreserving (Prod.swap : Plane → Plane) μ μ := by
    simp only [μ, Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  have hμ : MeasurePreserving φ μ μ := by
    refine ⟨φ.measurable,?_⟩
    ext U hU
    rw [Measure.map_apply φ.measurable hU]
    let V := Prod.swap ⁻¹' U
    have hV : MeasurableSet V := hU.preimage measurable_swap
    have hMeas : MeasurableSet (φ ⁻¹' U) := φ.measurable hU
    have hpre : μ (φ ⁻¹' U) = μ (Prod.swap ⁻¹' (φ ⁻¹' U)) :=
      (hswap.measure_preimage hMeas.nullMeasurableSet).symm
    have hpost : μ U = μ V := (hswap.measure_preimage hU.nullMeasurableSet).symm
    rw [hpre,hpost]
    simp only [μ,Measure.volume_eq_prod]
    rw [Measure.prod_apply (measurable_swap hMeas), Measure.prod_apply hV]
    let ν : Measure ℝ := volume
    have hi (z : ℝ) :
        ν (Prod.mk z ⁻¹' (Prod.swap ⁻¹' (φ ⁻¹' U))) = ν (Prod.mk (z+k 5) ⁻¹' V) := by
      have hs : Prod.mk z ⁻¹' (Prod.swap ⁻¹' (φ ⁻¹' U)) =
          (fun y : ℝ => y+(ζ*z+k 4)) ⁻¹' (Prod.mk (z+k 5) ⁻¹' V) := by
        ext y
        change (y+ζ*z+k 4,z+k 5) ∈ U ↔ (y+(ζ*z+k 4),z+k 5) ∈ U
        rw [add_assoc]
      rw [hs]
      exact (measurePreserving_add_right ν (ζ*z+k 4)).measure_preimage
        (measurable_prodMk_left hV).nullMeasurableSet
    change ∫⁻ z, ν (Prod.mk z ⁻¹' (Prod.swap ⁻¹' (φ ⁻¹' U))) ∂ν =
      ∫⁻ z, ν (Prod.mk z ⁻¹' V) ∂ν
    simp only [hi]
    exact (measurePreserving_add_right ν (k 5)).lintegral_comp
      (measurable_measure_prodMk_left hV)
  rw [hEq]
  have hφ := φ.measurableEmbedding.measurableSet_image.mpr hG
  exact ⟨hφ,by rw [← hμ.measure_preimage hφ.nullMeasurableSet, Set.preimage_image_eq _ φ.injective]⟩

end PaperI.ModerateCorridor
