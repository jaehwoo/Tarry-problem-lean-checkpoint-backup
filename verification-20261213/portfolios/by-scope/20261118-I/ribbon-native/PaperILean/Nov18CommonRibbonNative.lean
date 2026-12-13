import PaperILean.Nov18CommonRibbonCertificate
import PaperILean.Nov18CollarGoodEndpoint
import PaperILean.Nov18RibbonPositiveAperture

noncomputable section
namespace PaperI.CommonTail

open Set Filter MeasureTheory CommonNullAssignment WideRibbon ModerateCorridor CorridorBands
open VerticalRibbon OrderMIncidence PaperII.EndpointRangesWhole PaperII.QuarticConnection
open scoped Topology ContDiff Matrix ENNReal
private abbrev Plane := BoundedCharacteristic.Plane

/-- The fixed original label on a common ribbon with its selected physical sheet.
Both band dimensions are read from the certificate of this phase. -/
structure OriginalRibbonPhase {ι : Type} [DecidableEq ι] {k : ℕ} (m : ℕ)
    (F : CoefficientSpace k) (anchor : Fin 6 → ℝ) (P : ℝ)
    (e ratePow comparePow fmtSize fmtDegree u pp sp : ℕ) where
  Λ : ℝ
  U : ℝ
  Cyy : ℝ
  E : Set Plane
  c : Plane → ℝ
  d : Plane → ℝ
  v : Plane → ℝ
  retain : Plane → Prop
  labels : Finset ι
  rep : ι → Plane
  fixed : ι → Fin 6 → ℝ
  index : ι
  index_mem : index∈labels
  index_frame : fixed index=anchor
  tag : ℝ × ℝ
  route : CertificateRoute
  Q : OriginalRibbonBandResult F P Λ U Cyy (2*k) e ratePow comparePow fmtSize fmtDegree
    E c d v retain labels rep fixed route tag
  sheet : CollarH3.NullSheetData m F E c d P pp sp
  U_nonneg : 0≤U
  Cyy_nonneg : 0≤Cyy
  U_bound : U≤P^u
  Cyy_bound : Cyy≤P^u

private theorem wide_original_certificate_geometry_route {ι : Type} [DecidableEq ι] {k : ℕ}
    {F : CoefficientSpace k} {P Λ U B : ℝ} {e ratePow comparePow fmtSize fmtDegree : ℕ}
    {E : Set Plane} {c d v : Plane → ℝ} {retain : Plane → Prop} {labels : Finset ι}
    {rep : ι → Plane} {fixed : ι → Fin 6 → ℝ} {tag : ℝ × ℝ}
    {route : CertificateRoute} (hr : route=.moderateRibbon)
    (Q : OriginalRibbonBandResult F P Λ U B (2*k) e ratePow comparePow fmtSize fmtDegree
      E c d v retain labels rep fixed route tag)
    (hP : 2≤P) (hw : 1≤Q.w) (hH : 1≤Q.b-Q.a) (hWide : Q.b-Q.a≤Q.w)
    (i : ι) (hi : i∈labels) :
    let Γ := corridorMid Q.l Q.r
    let G := Q.certificate.prepared.goodParam
    let H := Q.b-Q.a
    let hA := wideOriginalGoodArea P Q.w H e
    (MeasurableSet (point Γ '' G) ∧ hA≤volume (point Γ '' G)) ∧
    ∀ q∈G, point Γ q∈E ∧ (endpointHaarPair (fixedEndpointFrame (fixed i) c d (point Γ q))).2
      ∈wideCandidateWindow P Q.w H ratePow comparePow := by
  subst route
  exact wide_original_certificate_geometry Q hP hw hH hWide i hi

private theorem prepared_wide_widths_from_original_ribbon_result_route {ι : Type} [DecidableEq ι]
    {k e ratePow comparePow fmtSize fmtDegree u nPow : ℕ}
    {F : CoefficientSpace k} {P Λ U B : ℝ} {E : Set Plane}
    {c d v : Plane → ℝ} {retain : Plane → Prop} {labels : Finset ι}
    {rep : ι → Plane} {fixed : ι → Fin 6 → ℝ} {tag : ℝ × ℝ}
    {route : CertificateRoute} (hr : route=.moderateRibbon)
    (Q : OriginalRibbonBandResult F P Λ U B (2*k) e ratePow comparePow fmtSize fmtDegree
      E c d v retain labels rep fixed route tag)
    (hP : 2≤P) (hw : 1≤Q.w) (hH : 1≤Q.b-Q.a) (hWide : Q.b-Q.a≤Q.w)
    (hE : IsOpen E) (hc : ContDiffOn ℝ ∞ c E) (hU0 : 0≤U) (hB0 : 0≤B)
    (hU : U≤P^u) (hB : B≤P^u) (hN : nullOriginalNormalBudget k≤P^nPow)
    (q : Plane) (hq : q∈Q.certificate.prepared.goodParam)
    (hΓ : ContDiffAt ℝ ∞ (corridorMid Q.l Q.r) q.1)
    (g : Fin 6 → ℝ) (hy : g 4=q.2+corridorMid Q.l Q.r q.1) (hz : g 5=q.1)
    (hx : g 2=c (point (corridorMid Q.l Q.r) q)) (hd : g 3=d (point (corridorMid Q.l Q.r) q)) :
    let E₀ := e+max ratePow comparePow+4
    let E₁ := e+e*(2*k)+(u+max nPow (ratePow+2))
    PreparedWideWidths (originalUpperCoefficientPullback F g) (widePreparedGraph g c)
      (centeredSeed (corridorMid Q.l Q.r) g) Q.w (Q.b-Q.a) (P^E₀) (P^E₁*Q.w) (P^E₁) := by
  subst route
  exact prepared_wide_widths_from_original_ribbon_result Q hP hw hH hWide hE hc hU0 hB0 hU hB hN q hq hΓ g hy hz hx hd

namespace OriginalRibbonPhase

variable {ι : Type} [DecidableEq ι] {k m : ℕ} {F : CoefficientSpace k}
    {anchor : Fin 6 → ℝ} {P : ℝ} {e ratePow comparePow fmtSize fmtDegree u pp sp : ℕ}
    (X : OriginalRibbonPhase (ι:=ι) m F anchor P e ratePow comparePow fmtSize fmtDegree u pp sp)

abbrev height : ℝ := X.Q.b-X.Q.a
abbrev width : ℝ := X.Q.w
abbrev aperture : ℝ := X.Q.certificate.prepared.transverse
abbrev Γ : ℝ → ℝ := corridorMid X.Q.l X.Q.r
abbrev physicalPoint (q : Plane) : Center :=
  centerOfPlane (physicalFixedProjection anchor X.c X.d (ModerateCorridor.point X.Γ q))

theorem unit : 1≤X.width ∧ 1≤X.height := original_ribbon_scales X.Q

theorem aperture_bounds (hP : 2≤P) :
    0<X.aperture ∧ X.aperture≤X.width ∧ X.width≤P^e*X.aperture := by
  have hh : 0<X.height := zero_lt_one.trans_le X.unit.2
  have harea : 0≤2*X.Q.cR*X.width*X.height := by
    have h : 0<X.Q.cR*X.width*X.height := X.Q.certificate.original.area_lower_pos
    nlinarith only [h]
  have h := X.Q.certificate.original.area_comparison
  rw [measureReal_def,X.Q.certificate.original.area,ENNReal.toReal_ofReal harea] at h
  have ha : X.aperture*X.height=2*X.Q.cR*X.width*X.height := by
    rw [aperture,X.Q.transverse_eq]; ring
  have hp : 0<P^e := pow_pos (by linarith) _
  refine ⟨X.Q.certificate.prepared.pos_short,le_of_mul_le_mul_right (ha.trans_le h.2) hh,?_⟩
  have hh' : (P^e)⁻¹*X.width≤X.aperture := by
    refine le_of_mul_le_mul_right (?_ : ((P^e)⁻¹*X.width)*X.height≤X.aperture*X.height) hh
    rw [mul_assoc]
    exact h.1.trans_eq ha.symm
  have := mul_le_mul_of_nonneg_left hh' hp.le
  rwa [← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul] at this

theorem good (hP : 2≤P) (hQE : PublishedRealSemialgebraicity)
    (hNash : PublishedOneVariableNashRegularity) :
    ∃ G : Set Plane, G⊆X.Q.certificate.prepared.goodParam ∧
      wideOriginalGoodArea P X.width X.height e≤volume (X.physicalPoint '' G) ∧
      ∀ q∈G, ContDiffAt ℝ ∞ X.Γ q.1 := by
  obtain ⟨G,_,hG,hGM,hGA,hΓ⟩ := original_ribbon_regular_good X.Q hQE hNash
  have hQ : X.Q.certificate.prepared.goodPhysical =
      ModerateCorridor.point X.Γ '' X.Q.certificate.prepared.goodParam := by
    rw [X.Q.certificate.prepared.goodPhysical_eq,X.Q.certificate.actual_patch]; rfl
  have hA := (X.Q.certificate.fixed_area X.index X.index_mem).2
  rw [(physical_fixed_area _ _ _ X.Q.certificate.prepared.goodPhysical_measurable).2,hQ] at hA
  refine ⟨G,hG,?_,hΓ⟩
  change _ ≤ volume ((centerOfPlane ∘ physicalFixedProjection anchor X.c X.d ∘ ModerateCorridor.point X.Γ) '' G)
  rw [Set.image_comp,Set.image_comp,volume_centerOfPlane_image,(physical_fixed_area _ _ _ hGM).2,hGA]
  apply le_trans (ENNReal.ofReal_le_ofReal _) hA
  have hp : 0<P^e := pow_pos (by linarith) _
  have ha := X.aperture_bounds hP
  have hh := mul_le_mul_of_nonneg_left ha.2.2 (inv_pos.mpr hp).le
  rw [← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul,aperture,X.Q.transverse_eq] at hh
  have h := mul_le_mul_of_nonneg_right hh (zero_le_one.trans X.unit.2)
  change (P^e)⁻¹*X.width*X.height/2 ≤ X.Q.cR*X.width*X.height
  linarith only [h]

theorem wide_point {nPow : ℕ}
    (hm : 2≤m) (hk : m+1≤k) (hP : 2≤P) (hWide : X.height<X.width)
    (hBudget : nullOriginalNormalBudget k≤P^nPow)
    (q : Plane) (hq : q∈X.Q.certificate.prepared.goodParam)
    (hΓ : ContDiffAt ℝ ∞ X.Γ q.1) :
    let p := ModerateCorridor.point X.Γ q
    let g := fixedEndpointFrame anchor X.c X.d p
    let J := originalUpperCoefficientPullback F anchor
    let c := originalGaussGraphPullback anchor (fun v : Fin 2→ℝ => X.c (v 0,v 1))
    let Γ := fixedFrameRibbonSeed anchor X.Γ
    X.physicalPoint q = ![g 4,g 5] ∧
      (∀ i, originalUpperCoefficientPullback J g (OrderMSlice.rowIndex .null hm hk i)=0) ∧
      (endpointHaarPair g).2∈wideCandidateWindow P X.width X.height ratePow comparePow ∧
      WideEndpointData m (originalUpperCoefficientPullback J g) (originalGaussGraphPullback g c)
        (centeredSeed Γ g) P X.width X.height (e+max ratePow comparePow+4)
          (e+e*(2*k)+(u+max nPow (ratePow+2))) pp sp := by
  let p := ModerateCorridor.point X.Γ q
  let g := endpointFrame X.c X.d p
  let rg := fixedEndpointFrame anchor X.c X.d p
  let c := fun v : Fin 2→ℝ => X.c (v 0,v 1)
  have hP₀ : 0<P := by linarith
  have hw' := X.unit.1
  have hH' := X.unit.2
  have hW' := hWide.le
  have hroute : X.route=.moderateRibbon := by
    rcases X.Q.actual_route with h|h
    · exact h
    · exact (not_le.mpr hWide h.2.1).elim
  have hgeom := wide_original_certificate_geometry_route hroute X.Q hP hw' hH' hW' X.index X.index_mem
  obtain ⟨hp,hR⟩ := hgeom.2 q hq
  rw [X.index_frame] at hR
  have hNear : ∀ᶠ z in 𝓝 p, z∈X.E := X.sheet.openE.mem_nhds hp
  have hr : ∀ᶠ z in 𝓝 p, originalNormalPhase F (m-1) ![X.c z,z.1,z.2]=0 :=
    hNear.mono (fun u hu => X.sheet.root u hu)
  have hc : ContDiffAt ℝ ∞ X.c p := X.sheet.smooth.contDiffAt (X.sheet.openE.mem_nhds hp)
  have hκ : originalNormalPhase F m ![X.c p,p.1,p.2]≠0 :=
    abs_pos.mp ((inv_pos.mpr (pow_pos hP₀ _)).trans_le (X.sheet.pivot_lower p hp))
  have hrows := wide_physical_rows_actual_tangent hm hk F X.c X.d p (hc.of_le (by decide)) hr hκ (X.sheet.null p hp)
  have hPrep := prepared_wide_widths_from_original_ribbon_result_route hroute X.Q hP hw' hH' hW'
    X.sheet.openE X.sheet.smooth X.U_nonneg X.Cyy_nonneg X.U_bound X.Cyy_bound hBudget q hq hΓ g
    (by change X.Γ q.1+q.2=q.2+X.Γ q.1; exact add_comm _ _) rfl rfl rfl
  dsimp only at hPrep
  have hEnd := wide_original_tangent_endpoint hm F X.c X.d p X.Γ _ _ pp sp hc hr
    (X.sheet.null p hp) (X.sheet.pivot_lower p hp) (X.sheet.pivot_upper p hp) (X.sheet.coeff p hp)
    (X.sheet.curvature_upper p hp) (X.sheet.mixed_lower p hp) hPrep
  have hF := originalUpperCoefficientPullback_relative F anchor g
  have hC := chosen_fixed_graph_pullback_relative anchor g c
  have hΓ' := chosen_fixed_seed_relative anchor g X.Γ
  have hRg : rg=originalUpperRelativeFrame anchor g := endpoint_fixed_relative _ _ _ _
  have hF₁ : originalUpperCoefficientPullback (originalUpperCoefficientPullback F anchor) rg =
      originalUpperCoefficientPullback F g := by simpa only [hRg] using hF
  have hC₁ : originalGaussGraphPullback rg (originalGaussGraphPullback anchor c) =
      widePreparedGraph g X.c := by simpa only [hRg] using hC
  have hΓ₁ : centeredSeed (fixedFrameRibbonSeed anchor X.Γ) rg=centeredSeed X.Γ g := by
    simpa only [hRg] using hΓ'
  dsimp only
  change _ ∧ (∀ i, originalUpperCoefficientPullback (originalUpperCoefficientPullback F anchor) rg _=0) ∧
    (endpointHaarPair rg).2∈_ ∧ WideEndpointData _ (originalUpperCoefficientPullback
      (originalUpperCoefficientPullback F anchor) rg) (originalGaussGraphPullback rg
        (originalGaussGraphPullback anchor c)) (centeredSeed (fixedFrameRibbonSeed anchor X.Γ) rg)
      _ _ _ _ _ _ _
  rw [hF₁,hC₁,hΓ₁]
  exact ⟨rfl,hrows,hR,hEnd⟩


end OriginalRibbonPhase
end PaperI.CommonTail
