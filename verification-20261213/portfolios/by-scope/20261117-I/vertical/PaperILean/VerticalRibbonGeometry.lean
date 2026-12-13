import PaperILean.OriginalWideRibbonGeometryRanges

noncomputable section
namespace PaperI.VerticalRibbon

open Set MeasureTheory WideRibbon ModerateCorridor CommonNullAssignment CorridorBands
open PaperII.EndpointRangesWhole OrderMIncidence
open scoped ENNReal

def verticalCandidateWindow (P L : ℝ) (e ratePow comparePow : ℕ) : Set Center :=
  centerOfPlane '' candidateBox (P^(max ratePow comparePow)) L (3*P^e*L^2)

def verticalGoodArea (L W : ℝ) : ℝ≥0∞ := ENNReal.ofReal (L*W/2)

theorem verticalCandidateWindow_measure (P L : ℝ) (e ratePow comparePow : ℕ)
    (hP : 0≤P) (hL : 0≤L) :
    MeasurableSet (verticalCandidateWindow P L e ratePow comparePow) ∧
      volume (verticalCandidateWindow P L e ratePow comparePow) =
        ENNReal.ofReal (720*P^(3*(max ratePow comparePow)+e)*L^4) := by
  constructor
  · have he : centerOfPlane = (MeasurableEquiv.finTwoArrow (α:=ℝ)).symm := by funext p; rfl
    rw [verticalCandidateWindow,he]
    exact MeasurableEquiv.measurableSet_image _ |>.mpr (measurableSet_Icc.prod measurableSet_Icc)
  · rw [verticalCandidateWindow,volume_centerOfPlane_image,candidateBox_volume (by positivity) hL (by positivity)]
    congr 1
    rw [pow_add,pow_mul']
    ring

theorem verticalCandidateWindow_ratio (P L W : ℝ) (e ratePow comparePow : ℕ)
    (hP : 2≤P) (hL : 0≤L) (hW : 0<W) :
    volume (verticalCandidateWindow P L e ratePow comparePow) ≤
      verticalGoodArea L W *
        ENNReal.ofReal (P^(3*(max ratePow comparePow)+e+11)*L^2*(L/W)) := by
  have hP0 : 0≤P := by linarith
  rw [(verticalCandidateWindow_measure P L e ratePow comparePow hP0 hL).2]
  unfold verticalGoodArea
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hFactor : (720:ℝ)≤P^11/2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hP 11
    norm_num at h
    linarith
  calc
    _ ≤ (P^11/2)*P^(3*(max ratePow comparePow)+e)*L^4 := by gcongr
    _ = _ := by rw [pow_add]; field_simp; ring

/-- The two inherited corridor aspect tests are based on its width
parameter, while the vertical derivative widths use the actual aperture.
Both tests place the same original good points in one vertical candidate
window. -/
theorem vertical_certificate_geometry {ι : Type} [DecidableEq ι] {k : ℕ}
    {F : CoefficientSpace k} {P Λ U B : ℝ} {e ratePow comparePow fmtSize fmtDegree N : ℕ}
    {E : Set Plane} {c d v : Plane → ℝ} {retain : Plane → Prop} {labels : Finset ι}
    {rep : ι → Plane} {fixed : ι → Fin 6 → ℝ} {route : CertificateRoute} {tag : ℝ × ℝ}
    (Q : OriginalRibbonBandResult F P Λ U B N e ratePow comparePow fmtSize fmtDegree
      E c d v retain labels rep fixed route tag)
    (hP : 2≤P) (hL : 1≤Q.b-Q.a) (hW : 1≤Q.certificate.prepared.transverse)
    (hWL : Q.certificate.prepared.transverse≤Q.b-Q.a) (i : ι) (hi : i∈labels) :
    let Γ := corridorMid Q.l Q.r
    let G := Q.certificate.prepared.goodParam
    let L := Q.b-Q.a
    let W := Q.certificate.prepared.transverse
    (W≤Q.w ∧ Q.w≤P^e*W) ∧
    (MeasurableSet (point Γ '' G) ∧ verticalGoodArea L W≤volume (point Γ '' G)) ∧
    ∀ q∈G, point Γ q∈E ∧ (endpointHaarPair (fixedEndpointFrame (fixed i) c d (point Γ q))).2
      ∈verticalCandidateWindow P L e ratePow comparePow := by
  let Γ := corridorMid Q.l Q.r
  let G := Q.certificate.prepared.goodParam
  let L := Q.b-Q.a
  let W := Q.certificate.prepared.transverse
  have hL0 : 0≤L := zero_le_one.trans hL
  have hW0 : 0≤W := zero_le_one.trans hW
  have hp : 0<P := by linarith
  have hp1 : 1≤P := by linarith
  have hQ : Q.certificate.prepared.goodPhysical = point Γ '' G := by
    rw [Q.certificate.prepared.goodPhysical_eq,Q.certificate.actual_patch]
    rfl
  have hA := (Q.certificate.fixed_area i hi).2
  rw [(physical_fixed_area (fixed i) c d Q.certificate.prepared.goodPhysical_measurable).2,hQ] at hA
  have hAreaPos : 0<Q.cR*Q.w*L := Q.certificate.original.area_lower_pos
  have hNorm := Q.certificate.original.area_comparison.1
  change (P^e)⁻¹*(Q.w*L)≤volume.real (ribbon Γ Q.a Q.b (Q.cR*Q.w)) at hNorm
  rw [measureReal_def,Q.certificate.original.area,ENNReal.toReal_ofReal (by linarith : 0≤2*Q.cR*Q.w*L)] at hNorm
  have hNorm' : Q.w≤P^e*W := by
    have hNorm'' : (P^e)⁻¹*(Q.w*L) ≤ W*L := by
      change _ ≤ Q.certificate.prepared.transverse*L
      rw [Q.transverse_eq]
      exact hNorm.trans_eq (by ring)
    have h := mul_le_mul_of_nonneg_left hNorm'' (pow_nonneg hp.le e)
    rw [← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hp.ne'),one_mul] at h
    have hLp : 0<L := zero_lt_one.trans_le hL
    exact le_of_mul_le_mul_right (h.trans_eq (by ring)) hLp
  have hWidth : W≤Q.w := by
    have hTop := Q.certificate.original.area_comparison.2
    change volume.real (ribbon Γ Q.a Q.b (Q.cR*Q.w)) ≤ Q.w*L at hTop
    rw [measureReal_def,Q.certificate.original.area,ENNReal.toReal_ofReal (by linarith : 0≤2*Q.cR*Q.w*L)] at hTop
    have hReal : W*L=2*Q.cR*Q.w*L := by
      change Q.certificate.prepared.transverse*L=_
      rw [Q.transverse_eq]
      ring
    exact le_of_mul_le_mul_right (hReal.trans_le hTop) (zero_lt_one.trans_le hL)
  have hCand : fixedEndpointProjection (fixed i) c d '' ribbon Γ Q.a Q.b (Q.cR*Q.w) ⊆
      candidateBox (P^(max ratePow comparePow)) L (3*P^e*L^2) := by
    by_cases h : Q.w≤L
    · refine ((Q.certificate.original.vertical h).2.1 i hi).trans
        (candidateBox_subset (by positivity) hL0 (by positivity) le_rfl ?_)
      have hPe : 1≤P^e := one_le_pow₀ hp1
      gcongr
      linarith
    · have hg := ((Q.certificate.original.wide (le_of_not_ge h)).2.2.1 i hi)
      refine hg.trans (candidateBox_subset (by positivity) hL0 ?_ le_rfl ?_)
      · have hw : 0≤Q.w := hL0.trans (le_of_not_ge h)
        positivity
      · have hh : Q.w≤P^e*L := hNorm'.trans (mul_le_mul_of_nonneg_left hWL (by positivity))
        change 3*Q.w*L≤3*P^e*L^2
        nlinarith only [mul_le_mul_of_nonneg_right hh hL0]
  refine ⟨⟨hWidth,hNorm'⟩,⟨hQ ▸ Q.certificate.prepared.goodPhysical_measurable,?_⟩,?_⟩
  · change ENNReal.ofReal (L*W/2)≤volume (point Γ '' G)
    refine (le_of_eq ?_).trans hA
    congr 1
    change L*Q.certificate.prepared.transverse/2=Q.cR*Q.w*L
    rw [Q.transverse_eq]
    ring
  · intro q hq
    have hq' : q∈ribbonParams Q.a Q.b (Q.cR*Q.w) := by
      have ht := Q.certificate.prepared.goodParam_subset hq
      rw [Q.certificate.actual_patch] at ht
      exact ht
    have hh : point Γ q∈ribbon Γ Q.a Q.b (Q.cR*Q.w) := ⟨q,hq',rfl⟩
    refine ⟨Q.certificate.original.in_outer hh,?_⟩
    refine ⟨fixedEndpointProjection (fixed i) c d (point Γ q), hCand ⟨_,hh,rfl⟩,?_⟩
    rw [endpointHaarPair_center]
    rfl

end PaperI.VerticalRibbon
