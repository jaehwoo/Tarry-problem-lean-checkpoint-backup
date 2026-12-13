import PaperILean.CommonNullLiteralModerate
import PaperILean.CommonNullActualParabolicRoster
import PaperILean.CommonNullReferenceSlot
import PaperILean.CommonNullRibbonParent
import PaperILean.CommonNullNarrowLimits
import PaperILean.CommonNullRibbonDimensions

/-! Both ribbon routes retain the actual longitudinal parent derivative
as well as the original short derivative, curvature and positive scalars. -/

namespace PaperI.CommonNullAssignment

open Set FirstOrder
open scoped ContDiff
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ModerateCorridor PaperI.GoodStrips
open PaperI.Preparation PaperII.EndpointRangesWhole
open PaperII.QuarticConnection (tangentFrame)
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {σ : Type} (G : Set (σ → ℝ)) := (univ : Set ℝ).Definable Language.ring G

def nullReferenceSideGraph {k : ℕ} {σ : Type} (G : SideGraph (NullScalarParameters k σ)) :
    SideGraph (NullScalarParameters k (σ ⊕ Unit)) :=
  {u | u ∘ Sum.map (Sum.map nullReferenceInclusion id) id ∈ G}

theorem nullReferenceSideGraph_definable {k : ℕ} {σ : Type}
    {G : SideGraph (NullScalarParameters k σ)} (hG : RD G) :
    RD (nullReferenceSideGraph G) := hG.preimage_comp _

theorem nullReferenceSideGraph_readout {k : ℕ} {σ : Type}
    {G : SideGraph (NullScalarParameters k σ)} {p : NullScalarParameters k σ → ℝ}
    {a b : ℝ} {l : ℝ → ℝ} (hG : SideReadout G p l a b) (z : ℝ) :
    SideReadout (nullReferenceSideGraph G) (nullReferenceParameters p z) l a b := by
  intro u hu y
  have he :
      Sum.elim (Sum.elim (nullReferenceParameters p z) (fun _ : Unit => u)) (fun _ : Unit => y) ∘
        Sum.map (Sum.map nullReferenceInclusion id) id =
      Sum.elim (Sum.elim p (fun _ : Unit => u)) (fun _ : Unit => y) := by
    funext i
    rcases i with ((i | i) | i) | i <;> rfl
  change (_ ∘ Sum.map (Sum.map nullReferenceInclusion id) id)∈G ↔ _
  rw [he]
  exact hG u hu y

abbrev RibbonReadoutIndex (k : ℕ) := NullReadoutIndex k ⊕ Unit

def ribbonScalarRoster {k : ℕ} (F : CoefficientSpace k) (c d : Plane → ℝ)
    (Γ : ℝ → ℝ) (ref : ℝ) : RibbonReadoutIndex k → Plane → ℝ :=
  Sum.elim (nullScalarRoster F c ref) (fun _ => ribbonParentVertical (nullNormalScalar F c 0) d Γ)

def ribbonScalarBudgets (k ratePow : ℕ) (P w U L B : ℝ) : RibbonReadoutIndex k → ℝ :=
  Sum.elim (parabolicScalarBudgets k U L B) (fun _ => U*(1+3*P^ratePow*w))

theorem prepare_literal_original_moderate_ribbon
    (hDD : PublishedEquispacedDividedDifferenceMeanValue) (hCell : PublishedFiniteConnectedCover)
    (hHardt : PublishedSemialgebraicHardtTriviality) (hQE : PublishedRealSemialgebraicity)
    (hNash : PublishedOneVariableNashRegularity) (hPiece : PublishedPiecewiseNashExtensions)
    {k : ℕ} (hk : 1≤k) {σ ι : Type} [Finite σ] [DecidableEq ι]
    (N scalePow ratePow widthPow comparePow radiusPow areaPow framePow packPow : ℕ)
    {L R : SideGraph (NullScalarParameters k σ)} (hL : RD L) (hR : RD R)
    {G : Set ((NullScalarParameters k σ ⊕ Fin 3) → ℝ)} (hG : RD G) :
    ∃ e : ℕ, ∀ {P τ a b w h cP T Λ U B : ℝ} {l r : ℝ → ℝ} {core E : Set Plane}
      {c d v : Plane → ℝ} {retain : Plane → Prop},
      (X : CellData P τ a b w h cP T scalePow ratePow widthPow l r core E d) →
      IsOpen E → ContDiffOn ℝ ∞ c E → 0≤U → 0≤B →
      ∀ p : NullScalarParameters k σ → ℝ,
      let F := p ∘ Sum.inl
      SideReadout L p l a b → SideReadout R p r a b → RealizesOn G p c E →
      (∀ q∈E,coefficientEuclideanNorm (originalUpperCoefficientPullback F (tangentFrame c d q))≤U) →
      (∀ q∈E,|derivX (derivX c) q|≤B) →
      (∀ q∈E,retain q) →
      ∀ (labels : Finset ι) (rep : ι → Plane) (fixed : ι → Fin 6 → ℝ),
      (∀ i∈labels,rep i∈graphCorridor a b l r) →
      (∀ i∈labels,∀ j,|fixedEndpointFrame (fixed i) c d (rep i) j|≤P^comparePow) →
      BandModelNeighborhoods labels rep (originalAffineHomogeneousMatrix ∘ fixed) E d P radiusPow areaPow framePow →
      ShortProjectionCaps.OriginalPacking labels (originalAffineHomogeneousMatrix ∘ fixed) Λ packPow →
      let Γ := corridorMid l r
      let ref := nullNormalScalar F c 0 (ModerateCorridor.point Γ ((a+b)/2,0))
      let roster := ribbonScalarRoster F c d Γ ref
      let amplitudes := ribbonScalarBudgets k ratePow P w U (geomLength w (b-a) h) B
      ∃ J : JointRibbonCertificate P Λ (P^(max ratePow comparePow)) e N (a:=a) (b:=b) (w:=w)
        (h:=h) (cP:=cP) l r E core c d v retain labels rep fixed roster amplitudes,
        J.prepared.longitudinal=b-a ∧ J.prepared.transverse=2*(cP*w) := by
  let L' := nullReferenceSideGraph L
  let R' := nullReferenceSideGraph R
  let M := cellCurveGraphs L' R' 2
  let GR := nullScalarRosterGraph (nullReferenceRelation G) (nullReferenceIndex k σ)
  have hL' : RD L' := nullReferenceSideGraph_definable hL
  have hR' : RD R' := nullReferenceSideGraph_definable hR
  have hM : RD M := cellCurveGraphs_definable hL' hR' 2
  have hGR : ∀ i, RD (GR i) := nullScalarRosterGraph_definable (nullReferenceRelation_definable hG) _
  let J (i : RibbonReadoutIndex k) := match i with
    | .inl j => horizontalRibbonFieldGraph (GR j) M
    | .inr _ => partialGraph true (horizontalRibbonFieldGraph (GR (Sum.inr 0)) M)
  have hJ : ∀ i,RD (J i) := by
    rintro (i | i)
    · exact horizontalRibbonFieldGraph_definable (hGR i) hM
    · exact partialGraph_definable true (horizontalRibbonFieldGraph_definable (hGR (Sum.inr 0)) hM)
  obtain ⟨e,hPrep⟩ := prepare_original_moderate_certificate_with_dimensions hDD hCell hHardt hQE hNash hPiece (ι:=ι)
    N scalePow ratePow widthPow comparePow radiusPow areaPow framePow packPow L' R' hL' hR' J hJ
  refine ⟨e,?_⟩
  intro P τ a b w h cP T Λ U B l r core E c d v retain X hE hc hU hB p F hl hr hG' hNorm hCurv hKeep labels
    rep fixed hMem hComp hModel hPack Γ ref roster amp
  let p' := nullReferenceParameters p ref
  have hLread : SideReadout L' p' l a b := nullReferenceSideGraph_readout hl ref
  have hRread : SideReadout R' p' r a b := nullReferenceSideGraph_readout hr ref
  have hReadM (z : ℝ) (hz : z∈Ioo a b) (y : ℝ) : Sum.elim p' ![z,y]∈M ↔ y=Γ z :=
    cellCurveGraphs_readout hLread hRread 2 z hz y
  have hW := X.unit_scales.1
  have hH := X.unit_scales.2.1
  have hh := X.unit_scales.2.2.1
  have hPos : 0<cP*w := mul_pos X.ribbon_width_pos (by linarith)
  have hRbound : cP*w≤w :=
    mul_le_of_le_one_left (by linarith) (X.ribbon_width_upper.trans (by norm_num))
  have hStrip : ribbon Γ a b (cP*w)⊆graphCorridor a b l r :=
    ribbon_contained (fun z hz => hRbound.trans (X.halfwidth z hz).1)
  have hMap : MapsTo (ModerateCorridor.point Γ) (ribbonParams a b (cP*w)) E :=
    fun q hq => X.cell_in_outer (hStrip ⟨q,hq,rfl⟩)
  have hParent (q : Plane) (hq : q∈E) : DifferentiableAt ℝ (nullNormalScalar F c 0) q ∧
      |fderiv ℝ (nullNormalScalar F c 0) q (1,0)|≤U ∧ |fderiv ℝ (nullNormalScalar F c 0) q (d q,1)|≤U :=
    ⟨((nullNormalScalar_contDiffOn F hc 0).contDiffAt (hE.mem_nhds hq)).differentiableAt (by simp),
      nullOriginalParent_gradient_bound hk F ((hc.contDiffAt (hE.mem_nhds hq)).differentiableAt (by simp)) (hNorm q hq)⟩
  have hRC (i : NullReadoutIndex k) : RealizesOn (horizontalRibbonFieldGraph (GR i) M) p'
      (nullScalarRoster F c ref i ∘ ModerateCorridor.point Γ) (ribbonParams a b (cP*w)) :=
    horizontalRibbonFieldGraph_realize (originalReferencedScalarRoster_realize hE hG' ref i) hReadM hMap
  have hStereo : RealizesOn (partialGraph true (horizontalRibbonFieldGraph (GR (Sum.inr 0)) M)) p'
      (ribbonParentVertical (nullNormalScalar F c 0) d Γ ∘ ModerateCorridor.point Γ) (ribbonParams a b (cP*w)) := by
    have hf : ∀ q∈ribbonParams a b (cP*w),
        DifferentiableAt ℝ (nullScalarRoster F c ref (Sum.inr 0)) (ModerateCorridor.point Γ q) := by
      intro q hq
      exact ((hParent _ (hMap hq)).1.hasFDerivAt.sub_const ref).differentiableAt
    have h := (ribbonParentFields_realize (d:=d) (hRC (Sum.inr 0)) hf X.center_diff).2
    have he (q : Plane) : fderiv ℝ (nullScalarRoster F c ref (Sum.inr 0)) q =
        fderiv ℝ (nullNormalScalar F c 0) q := by
      change fderiv ℝ (fun p => nullNormalScalar F c 0 p-ref) q = _
      exact fderiv_sub_const _
    simpa only [ribbonParentVertical,ribbonParentHorizontal,Function.comp_def,he] using h
  have hRRead : ∀ i,RealizesOn (J i) p' (roster i ∘ ModerateCorridor.point Γ) (ribbonParams a b (cP*w)) := by
    rintro (i | i)
    · exact hRC i
    · exact hStereo
  have hSmooth (a' b' : ℝ) (hAB : Ioo a' b'⊆Ioo a b) (hAn : AnalyticOnNhd ℝ Γ (Ioo a' b')) :
      ∀ i,ContDiffOn ℝ ∞ (roster i ∘ ModerateCorridor.point Γ) (ribbonParams a' b' (cP*w)) := by
    have hG : ContDiffOn ℝ ∞ Γ (Ioo a' b') := hAn.contDiffOn_of_completeSpace
    have hSub : MapsTo (ModerateCorridor.point Γ) (ribbonParams a' b' (cP*w)) E :=
      fun q hq => hMap ⟨hAB hq.1,hq.2⟩
    have hΓ' := hG.comp contDiff_fst.contDiffOn
      (show MapsTo Prod.fst (ribbonParams a' b' (cP*w)) (Ioo a' b') from fun _ h => h.1)
    have hPoint : ContDiffOn ℝ ∞ (ModerateCorridor.point Γ) (ribbonParams a' b' (cP*w)) :=
      (hΓ'.add contDiff_snd.contDiffOn).prodMk contDiff_fst.contDiffOn
    rintro (i | i)
    · exact (nullScalarRoster_contDiffOn F hE hc ref i).comp hPoint hSub
    · exact (ribbonParentFields_contDiffOn (d:=d) hE (nullNormalScalar_contDiffOn F hc 0) hG hSub).2
  have hParentBound := ribbonParent_centered_bound (by linarith : a<b) hPos hRbound hh hU X.center_diff
    X.residual (fun q hq => hParent _ (hMap hq))
  have hPr : 1≤P^ratePow := one_le_pow₀ (by linarith [X.P_lower])
  have hDefect := relative_discrepancy hPr (by linarith : 0<w) hRbound X.unit_scales.2.2.2
    (fun z hz => (X.halfwidth z hz).1) X.slope_diff X.horiz_rate X.residual
  have hAmpNonneg : ∀ i,0≤amp i := by
    rintro (i | i)
    · exact parabolicScalarBudgets_nonnegative hU ((show 0≤w by linarith).trans (le_max_left ..)) hB i
    · change 0≤U*(1+3*P^ratePow*w)
      positivity
  have hAmp : ∀ i q,q∈ribbonParams a b (cP*w) → |roster i (ModerateCorridor.point Γ q)|≤amp i := by
    intro i q hq
    have hp := hMap hq
    rcases i with (i | i) | i
    · exact nullNormalScalar_bound_of_refocused F c i (ModerateCorridor.point Γ q) (tangentFrame c d (ModerateCorridor.point Γ q))
        rfl rfl rfl hU (hNorm _ hp)
    · fin_cases i
      · exact hParentBound q hq
      · change |derivX (nullNormalScalar F c 0) (ModerateCorridor.point Γ q)|≤U
        exact physical_horizontal_readout (hParent _ hp).1 ▸ (hParent _ hp).2.1
      · exact hCurv _ hp
    · exact ribbonParentVertical_bound (hParent _ hp).2.1 (hParent _ hp).2.2 (hDefect q hq)
  exact hPrep X p' hLread hRread hKeep labels rep fixed hMem hComp hModel hPack roster amp
    hAmpNonneg hRRead hSmooth hAmp

end

end PaperI.CommonNullAssignment
