import PaperILean.OrderMHaarCoordinates
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! The original window, after fixing the full normalized slice and the endpoint coordinates. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace PaperI.OrderMIncidence

open OrderMSlice NormalFibers OriginalHaarWindowMeasures OriginalHaarArbitraryPhase

private def frameToQuad (w : FrameSpace) : I2385ProductHaar.Quad :=
  (w 3, (w 1, (w 2, w 0)))

private def frameToQuad_preserves : MeasurePreserving frameToQuad := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 3
  let e' := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 1
  let e'' := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 1
  let e''' := MeasurableEquiv.funUnique (Fin 1) ℝ
  have p := volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 3
  have p' := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 1
  have p'' := volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 1
  have p''' := volume_preserving_funUnique (Fin 1) ℝ
  have hp := ((MeasurePreserving.id (volume : Measure ℝ)).prod
      (((MeasurePreserving.id (volume : Measure ℝ)).prod
        (((MeasurePreserving.id (volume : Measure ℝ)).prod p''').comp p'')).comp p')).comp p
  have he : Prod.map id (Prod.map id (Prod.map id e''' ∘ e'') ∘ e') ∘ e = frameToQuad := by
    funext w
    rfl
  rw [← he]
  exact hp

private theorem map_null_body :
    Measure.map (body .null) (volume : Measure FrameSpace) = subgroupHaar .H0 := by
  have he : body .null = I2385ProductHaar.h0Coordinates ∘ frameToQuad := by
    funext u
    ext i
    fin_cases i <;> rfl
  rw [he, ← Measure.map_map I2385ProductHaar.continuous_h0Coordinates.measurable
    frameToQuad_preserves.measurable, frameToQuad_preserves.map_eq]
  rfl

private def gaussPermutation : FrameSpace → FrameSpace :=
  fun w => ![w 2, w 0, w 3, w 1]

private theorem gaussPermutation_preserves : MeasurePreserving gaussPermutation := by
  let f : Fin 4 ≃ Fin 4 :=
    (Equiv.swap 0 2).trans ((Equiv.swap 1 2).trans (Equiv.swap 2 3))
  have he : (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ) f : FrameSpace → FrameSpace) =
      gaussPermutation := by
    funext w i
    fin_cases i <;> rfl
  rw [← he]
  exact volume_measurePreserving_piCongrLeft (fun _ : Fin 4 => ℝ) f

private theorem map_gauss_body :
    Measure.map (body .gauss) (volume : Measure FrameSpace) = subgroupHaar .H := by
  have he : body .gauss = HaarCosetMeasure.embed ∘ gaussPermutation := by
    funext w
    ext i
    fin_cases i <;> rfl
  rw [he, ← Measure.map_map HaarCosetMeasure.continuous_embed.measurable
    gaussPermutation_preserves.measurable, gaussPermutation_preserves.map_eq]
  rfl

theorem map_body_volume (chart : Chart) :
    Measure.map (body chart) (volume : Measure FrameSpace) =
      subgroupHaar (if chart = .null then .H0 else .H) := by
  cases chart
  · exact map_null_body
  · exact map_gauss_body

private theorem subgroup_inv_preserves (K : OriginalHaarSubgroup) :
    Measure.map originalUpperAffineInv (subgroupHaar K) = subgroupHaar K := by
  cases K
  · exact PhysicalH0Inverse.map_inv_haar0
  · change Measure.map originalUpperAffineInv (Measure.map I2385ProductHaar.h3Coordinates volume) =
      Measure.map I2385ProductHaar.h3Coordinates volume
    have he : originalUpperAffineInv ∘ I2385ProductHaar.h3Coordinates =
        I2385ProductHaar.h3Coordinates ∘ (fun r : I2385ProductHaar.Triple => -r) := by
      funext r
      ext i
      fin_cases i <;> simp [originalUpperAffineInv, I2385ProductHaar.h3Coordinates]
    have hneg : MeasurePreserving (fun r : I2385ProductHaar.Triple => -r) volume volume :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
        ((Measure.measurePreserving_neg (volume : Measure ℝ)).prod
          (Measure.measurePreserving_neg (volume : Measure ℝ)))
    rw [Measure.map_map PhysicalH0Inverse.measurable_inv
      I2385ProductHaar.continuous_h3Coordinates.measurable, he,
      ← Measure.map_map I2385ProductHaar.continuous_h3Coordinates.measurable measurable_neg,
      hneg.map_eq]
  · change Measure.map originalUpperAffineInv (Measure.map HaarCosetMeasure.embed volume) =
      Measure.map HaarCosetMeasure.embed volume
    have he : originalUpperAffineInv ∘ HaarCosetMeasure.embed =
        HaarCosetMeasure.embed ∘ (fun r : HaarCosetMeasure.Coordinates => -r) := by
      funext r
      ext i
      fin_cases i <;> simp [originalUpperAffineInv, HaarCosetMeasure.embed]
    rw [Measure.map_map PhysicalH0Inverse.measurable_inv
      HaarCosetMeasure.continuous_embed.measurable, he,
      ← Measure.map_map HaarCosetMeasure.continuous_embed.measurable measurable_neg,
      (Measure.measurePreserving_neg (volume : Measure HaarCosetMeasure.Coordinates)).map_eq]

def inverseWindow {k : ℕ} (W : Set (CoefficientSpace k)) (J : CoefficientSpace k)
    (g₀ : Upper) (right : Bool) : Set Upper :=
  {g | originalUpperCoefficientPullback J
    (originalUpperAffineInv
      (if right then originalUpperAffineComp g g₀ else originalUpperAffineComp g₀ g)) ∈ W}

def orbitCosetWindow {k : ℕ} (K : OriginalHaarSubgroup) (W : Set (CoefficientSpace k))
    (J : CoefficientSpace k) (g₀ : Upper) (right : Bool) : Set Upper :=
  {g | g ∈ originalHaarSubgroupSet K ∧
    ∃ F ∈ W, ∀ x : PhysicalSpace,
      phase F x = normalizedAlong (phase J)
        (if right then originalUpperAffineComp g g₀ else originalUpperAffineComp g₀ g) x}

theorem measurable_inverseWindow {k : ℕ} (W : Set (CoefficientSpace k))
    (hW : MeasurableSet W) (J : CoefficientSpace k) (g₀ : Upper) (right : Bool) :
    MeasurableSet (inverseWindow W J g₀ right) := by
  have h : Continuous (originalUpperCoefficientPullback J) :=
    (smooth_pullback (fun _ => J) id contDiff_const contDiff_id).continuous
  cases right
  · exact (h.measurable.comp (PhysicalH0Inverse.measurable_inv.comp
      (I2385ProductHaar.measurable_comp_left g₀))) hW
  · exact (h.measurable.comp (PhysicalH0Inverse.measurable_inv.comp
      (I2385ProductHaar.measurable_comp_right g₀))) hW

private theorem subgroup_support {k : ℕ} (chart : Chart) (W : Set (CoefficientSpace k))
    (J : CoefficientSpace k) (g₀ : Upper) (right : Bool)
    (hW : MeasurableSet W) :
    subgroupHaar (if chart = .null then .H0 else .H) (inverseWindow W J g₀ right) =
      subgroupHaar (if chart = .null then .H0 else .H)
        (inverseWindow W J g₀ right ∩ originalHaarSubgroupSet
          (if chart = .null then .H0 else .H)) := by
  have hK : MeasurableSet (originalHaarSubgroupSet
      (if chart = .null then .H0 else .H)) := by
    cases chart <;> apply IsClosed.measurableSet <;>
    exact (isClosed_eq (continuous_apply _) continuous_const).inter
      (isClosed_eq (continuous_apply _) continuous_const)
  rw [← map_body_volume, Measure.map_apply (smooth_body chart).continuous.measurable
    (measurable_inverseWindow W hW J g₀ right),
    Measure.map_apply (smooth_body chart).continuous.measurable
      ((measurable_inverseWindow W hW J g₀ right).inter hK)]
  congr 1
  ext w
  cases chart <;> simp [originalHaarSubgroupSet, body, OrderMSlice.nullSubgroup,
    GaussHTransverseJacobian.sourceCoordinates]

theorem inverseWindow_le_orbit {k : ℕ} (K : OriginalHaarSubgroup)
    (W : Set (CoefficientSpace k)) (J : CoefficientSpace k) (g₀ : Upper) (right : Bool) :
    subgroupHaar K (inverseWindow W J g₀ right ∩ originalHaarSubgroupSet K) ≤
      subgroupHaar K (orbitCosetWindow K W J (originalUpperAffineInv g₀) (!right)) := by
  let S := orbitCosetWindow K W J (originalUpperAffineInv g₀) (!right)
  have hsub : inverseWindow W J g₀ right ∩ originalHaarSubgroupSet K ⊆
      originalUpperAffineInv ⁻¹' S := by
    intro u hu
    let a := if right then originalUpperAffineComp u g₀ else originalUpperAffineComp g₀ u
    have hw : originalUpperCoefficientPullback J (originalUpperAffineInv a) ∈ W := hu.1
    refine ⟨subgroup_inv_mem K u hu.2, originalUpperCoefficientPullback J (originalUpperAffineInv a),
      hw, ?_⟩
    intro x
    rw [phase_pullback_normalized]
    cases right
    · change normalizedAlong (phase J) (originalUpperAffineInv (originalUpperAffineComp g₀ u)) x =
        normalizedAlong (phase J) (originalUpperAffineComp (originalUpperAffineInv u)
          (originalUpperAffineInv g₀)) x
      rw [PhysicalH0Inverse.inv_comp]
    · change normalizedAlong (phase J) (originalUpperAffineInv (originalUpperAffineComp u g₀)) x =
        normalizedAlong (phase J) (originalUpperAffineComp (originalUpperAffineInv g₀)
          (originalUpperAffineInv u)) x
      rw [PhysicalH0Inverse.inv_comp]
  calc
    _ ≤ subgroupHaar K (originalUpperAffineInv ⁻¹' S) := measure_mono hsub
    _ ≤ (Measure.map originalUpperAffineInv (subgroupHaar K)) S :=
      Measure.le_map_apply PhysicalH0Inverse.measurable_inv.aemeasurable S
    _ = _ := by rw [subgroup_inv_preserves]

/-- Null and Gauss fibers use the same original Lie-subgroup pivot as the fixed frame. -/
theorem haar_frame_window_le {k : ℕ} (chart : Chart)
    (W : Set (CoefficientSpace k)) (hW : MeasurableSet W) (J : CoefficientSpace k)
    (v : Center) (C : ℝ≥0∞)
    (hH : ∀ g₀, subgroupHaar (if chart = .null then .H0 else .H)
      (orbitCosetWindow (if chart = .null then .H0 else .H) W J g₀
        (if chart = .null then false else true)) ≤ C) :
    (volume : Measure FrameSpace) {w |
      originalUpperCoefficientPullback J (originalUpperAffineInv (haarFrame chart w v)) ∈ W}
      ≤ C := by
  let right := if chart = .null then true else false
  let K := if chart = .null then OriginalHaarSubgroup.H0 else .H
  have he : {w | originalUpperCoefficientPullback J (originalUpperAffineInv (haarFrame chart w v)) ∈ W} =
      (body chart) ⁻¹' inverseWindow W J (seed chart v) right := by
    cases chart <;> rfl
  rw [he, ← Measure.map_apply (smooth_body chart).continuous.measurable
    (measurable_inverseWindow W hW J (seed chart v) right), map_body_volume,
    subgroup_support chart W J (seed chart v) right hW]
  apply (inverseWindow_le_orbit K W J (seed chart v) right).trans
  cases chart <;> exact hH _


private theorem orbitCosetWindow_left {k : ℕ} (K : OriginalHaarSubgroup)
    (W : Set (CoefficientSpace k)) (J : CoefficientSpace k) (g₀ : Upper) :
    orbitCosetWindow K W J g₀ false = {g | g ∈ originalHaarSubgroupSet K ∧
      ∃ F ∈ W, ∀ x : PhysicalSpace,
        phase F x = normalizedAlong (phase J) (originalUpperAffineComp g₀ g) x} :=
  rfl

private theorem orbitCosetWindow_right {k : ℕ} (K : OriginalHaarSubgroup)
    (W : Set (CoefficientSpace k)) (J : CoefficientSpace k) (g₀ : Upper) :
    orbitCosetWindow K W J g₀ true = {g | g ∈ originalHaarSubgroupSet K ∧
      ∃ F ∈ W, ∀ x : PhysicalSpace,
        phase F x = normalizedAlong (phase J) (originalUpperAffineComp g g₀) x} :=
  rfl

theorem exact_haar_window_bounds
    (hCell : PublishedSemialgebraicCellDecomposition)
    (hPath : PublishedSemialgebraicPathConnectedness)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity)
    (hNash : PublishedOneVariableNashRegularity)
    (hPiece : PublishedPiecewiseNashExtensions) (k s D : ℕ) (c : ℝ) :
    ∃ A₀ b : ℝ, 1 ≤ A₀ ∧ 0 ≤ b ∧
      ∀ (K : OriginalHaarSubgroup) (A : Finset (MvPolynomial (MonomialIndex k) ℝ))
        (W : Set (CoefficientSpace k)), A.card ≤ s → (∀ q ∈ A, q.totalDegree ≤ D) →
        PolynomialSignDetermined A W → ∀ P : ℝ, 2 ≤ P →
        (∀ F ∈ W, coefficientEuclideanNorm F ≤ P ^ c) →
        (∀ F ∈ W, P ^ (-c) ≤ originalHaarPhysicalLeastSingularValue K F) →
        ∀ (J : CoefficientSpace k) (g₀ : Upper) (right : Bool), (right = true → K = .H) →
          subgroupHaar K (orbitCosetWindow K W J g₀ right) ≤ ENNReal.ofReal (A₀ * P ^ b) := by
  obtain ⟨A₀, hA₀, hMain⟩ := originalFrameHaarFiber_literal hCell hPath hHardt hQE hNash hPiece k s D
  obtain ⟨b, hb, hMain⟩ := hMain c
  refine ⟨A₀, b, hA₀, hb, ?_⟩
  intro K A W hA hD hW P hP hnorm hpiv J g₀ right hr
  have h := hMain K A W hA hD hW P hP hnorm hpiv (phase J) g₀
  cases right
  · rw [orbitCosetWindow_left]
    exact h.1
  · rw [orbitCosetWindow_right]
    exact h.2 (hr rfl)

/-- The H3 alternative retains all four rows of the null incidence and slices the actual
additive shear coordinate of H0 over the supplied interval. -/
theorem null_h3_frame_window_le {k : ℕ} (W : Set (CoefficientSpace k))
    (hW : MeasurableSet W) (J : CoefficientSpace k) (v : Center)
    {I : Set ℝ} (hI : MeasurableSet I) (C : ℝ≥0∞)
    (hH : ∀ g₀, subgroupHaar .H3 (orbitCosetWindow .H3 W J g₀ false) ≤ C) :
    (volume : Measure FrameSpace) {w |
      originalUpperCoefficientPullback J (originalUpperAffineInv (haarFrame .null w v)) ∈ W ∧
        w 3 ∈ I} ≤ C * (volume : Measure ℝ) I := by
  let Z := inverseWindow W J (seed .null v) true
  let Zi := Z ∩ I2385ProductHaar.shearWindow I
  have hZ := measurable_inverseWindow W hW J (seed .null v) true
  have hZi := hZ.inter (I2385ProductHaar.measurableSet_shearWindow hI)
  have he : {w | originalUpperCoefficientPullback J
      (originalUpperAffineInv (haarFrame .null w v)) ∈ W ∧ w 3 ∈ I} = (body .null) ⁻¹' Zi := by
    ext w
    rfl
  rw [he, ← Measure.map_apply (smooth_body .null).continuous.measurable hZi, map_null_body]
  let p : Upper → ℝ≥0∞ := Z.indicator 1
  have hm : Measurable p := measurable_const.indicator hZ
  have hmeas : subgroupHaar .H0 Zi =
      ∫⁻ t in I, ∫⁻ u : I2385ProductHaar.Triple,
        p (originalUpperAffineComp (I2385ProductHaar.h3Coordinates u) (I2385ProductHaar.shear t)) := by
    change I2385ProductHaar.haar0 Zi = _
    rw [← (I2385ProductHaar.restricted_product_haar_lintegral hI p hm).2]
    rw [show p = Z.indicator (fun _ => 1) by rfl,
      lintegral_indicator_const hZ, one_mul, Measure.restrict_apply hZ]
  rw [hmeas]
  have ht (t : ℝ) : (∫⁻ u : I2385ProductHaar.Triple,
        p (originalUpperAffineComp (I2385ProductHaar.h3Coordinates u) (I2385ProductHaar.shear t))) ≤ C := by
    rw [← I2385ProductHaar.haar3_lintegral_right t p hm]
    let g₀ := originalUpperAffineComp (I2385ProductHaar.shear t) (seed .null v)
    let Z' := inverseWindow W J g₀ true
    have hZ' := measurable_inverseWindow W hW J g₀ true
    have heq : (fun u : Upper => p (originalUpperAffineComp u (I2385ProductHaar.shear t))) =
        Z'.indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext u
      have hu : originalUpperAffineComp u (I2385ProductHaar.shear t) ∈ Z ↔ u ∈ Z' := by
        change originalUpperCoefficientPullback J
          (originalUpperAffineInv (originalUpperAffineComp
            (originalUpperAffineComp u (I2385ProductHaar.shear t)) (seed .null v))) ∈ W ↔
          originalUpperCoefficientPullback J
            (originalUpperAffineInv (originalUpperAffineComp u g₀)) ∈ W
        rw [originalUpperAffineComp_assoc]
      by_cases hx : u ∈ Z'
      · simp [p, hx, hu.mpr hx]
      · have hn : originalUpperAffineComp u (I2385ProductHaar.shear t) ∉ Z := fun h => hx (hu.mp h)
        simp [p, hx, hn]
    rw [heq, lintegral_indicator_const hZ', one_mul]
    have hK : MeasurableSet (originalHaarSubgroupSet .H3) :=
      ((isClosed_eq (continuous_apply 3) continuous_const).inter
        ((isClosed_eq (continuous_apply 4) continuous_const).inter
          (isClosed_eq (continuous_apply 5) continuous_const))).measurableSet
    have hs : I2385ProductHaar.haar3 Z' =
        subgroupHaar .H3 (Z' ∩ originalHaarSubgroupSet .H3) := by
      change I2385ProductHaar.haar3 Z' = I2385ProductHaar.haar3 (_ ∩ _)
      rw [I2385ProductHaar.haar3, Measure.map_apply
        I2385ProductHaar.continuous_h3Coordinates.measurable hZ', Measure.map_apply
        I2385ProductHaar.continuous_h3Coordinates.measurable (hZ'.inter hK)]
      congr 1
      ext u
      simp [originalHaarSubgroupSet, I2385ProductHaar.h3Coordinates]
    rw [hs]
    exact (inverseWindow_le_orbit .H3 W J g₀ true).trans (hH _)
  exact (lintegral_mono ht).trans_eq (setLIntegral_const _ _)

end PaperI.OrderMIncidence
