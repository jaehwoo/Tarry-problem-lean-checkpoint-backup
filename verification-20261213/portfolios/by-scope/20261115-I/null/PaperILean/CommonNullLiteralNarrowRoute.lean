import PaperILean.CommonNullLiteralRibbonRoute

/-! The fixed-width vertical route keeps the same actual midpoint,
original indices, and jointly prepared scalar/seed set. -/

namespace PaperI.CommonNullAssignment

open Set FirstOrder
open scoped ContDiff
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ModerateCorridor PaperI.GoodStrips
open PaperI.Preparation PaperII.EndpointRangesWhole
open PaperII.QuarticConnection (tangentFrame)
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {σ : Type} (G : Set (σ → ℝ)) := (univ : Set ℝ).Definable Language.ring G

private def widthParameterAssoc {k : ℕ} {σ : Type} :
    NullScalarParameters k σ ⊕ Unit → NullScalarParameters k (σ ⊕ Unit)
  | .inl (.inl i) => .inl i
  | .inl (.inr j) => .inr (.inl j)
  | .inr j => .inr (.inr j)

def fixedWidthNullSide {k : ℕ} {σ : Type} (M : SideGraph (NullScalarParameters k σ)) (sgn : ℝ) :
    SideGraph (NullScalarParameters k (σ ⊕ Unit)) :=
  {q | q ∘ Sum.map (Sum.map widthParameterAssoc id) id ∈ fixedWidthSide M sgn}

theorem fixedWidthNullSide_definable {k : ℕ} {σ : Type} [Finite σ]
    {M : SideGraph (NullScalarParameters k σ)} (hM : RD M) (sgn : ℝ) :
    RD (fixedWidthNullSide M sgn) := (fixedWidthSide_definable hM sgn).preimage_comp _

theorem fixedWidthNullSide_realize {k : ℕ} {σ : Type}
    {M : SideGraph (NullScalarParameters k σ)} {p : NullScalarParameters k σ → ℝ}
    {Γ : ℝ → ℝ} {a b w : ℝ} (hM : SideReadout M p Γ a b) (sgn : ℝ) :
    SideReadout (fixedWidthNullSide M sgn) (nullReferenceParameters p w) (fun z => Γ z+sgn*w) a b := by
  intro q hq y
  have he :
      Sum.elim (Sum.elim (nullReferenceParameters p w) (fun _ : Unit => q)) (fun _ : Unit => y) ∘
        Sum.map (Sum.map widthParameterAssoc id) id =
      Sum.elim (Sum.elim (Sum.elim p (fun _ : Unit => w)) (fun _ : Unit => q)) (fun _ : Unit => y) := by
    funext i
    rcases i with (((i | i) | i) | i) | i <;> rfl
  change (_ ∘ Sum.map (Sum.map widthParameterAssoc id) id)∈fixedWidthSide M sgn ↔ _
  rw [he]
  exact fixedWidthSide_readout hM sgn q hq y

theorem prepare_literal_original_narrow_ribbon
    (hDD : PublishedEquispacedDividedDifferenceMeanValue) (hCell : PublishedFiniteConnectedCover)
    (hHardt : PublishedSemialgebraicHardtTriviality) (hQE : PublishedRealSemialgebraicity)
    (hNash : PublishedOneVariableNashRegularity) (hPiece : PublishedPiecewiseNashExtensions)
    {k : ℕ} (hk : 1≤k) {σ ι : Type} [Finite σ] [DecidableEq ι]
    (N scalePow ratePow widthPow comparePow radiusPow areaPow framePow packPow : ℕ)
    {M : SideGraph (NullScalarParameters k σ)} (hM : RD M)
    {G : Set ((NullScalarParameters k σ ⊕ Fin 3) → ℝ)} (hG : RD G) :
    ∃ e : ℕ, ∀ {P τ a b w cP T Λ U B : ℝ} {Γ : ℝ → ℝ} {E : Set Plane}
      {c d v : Plane → ℝ} {retain : Plane → Prop},
      let l := narrowLeft Γ w
      let r := narrowRight Γ w
      let core := graphCorridor a b l r
      (X : CellData P τ a b w (1/2) cP T scalePow ratePow widthPow l r core E d) →
      w≤b-a → IsOpen E → ContDiffOn ℝ ∞ c E → 0≤U → 0≤B →
      ∀ p : NullScalarParameters k σ → ℝ,
      let F := p ∘ Sum.inl
      SideReadout M p Γ a b → RealizesOn G p c E →
      (∀ q∈E,coefficientEuclideanNorm (originalUpperCoefficientPullback F (tangentFrame c d q))≤U) →
      (∀ q∈E,|derivX (derivX c) q|≤B) →
      (∀ q∈E,retain q) →
      ∀ (labels : Finset ι) (rep : ι → Plane) (fixed : ι → Fin 6 → ℝ),
      (∀ i∈labels,rep i∈core) →
      (∀ i∈labels,∀ j,|fixedEndpointFrame (fixed i) c d (rep i) j|≤P^comparePow) →
      BandModelNeighborhoods labels rep (originalAffineHomogeneousMatrix ∘ fixed) E d P radiusPow areaPow framePow →
      ShortProjectionCaps.OriginalPacking labels (originalAffineHomogeneousMatrix ∘ fixed) Λ packPow →
      let ref := nullNormalScalar F c 0 (ModerateCorridor.point Γ ((a+b)/2,0))
      let roster := ribbonScalarRoster F c d Γ ref
      let amplitudes := ribbonScalarBudgets k ratePow P w U (b-a) B
      ∃ J : JointRibbonCertificate P Λ (P^(max ratePow comparePow)) e N (a:=a) (b:=b) (w:=w)
        (h:=1/2) (cP:=cP) l r E core c d v retain labels rep fixed roster amplitudes,
        J.prepared.asVertical.patch = .verticalRibbon Γ a b (cP*w) ∧
        (J.original.L,J.original.W) = (lowerDyadicScale (b-a),lowerDyadicScale w) ∧
        J.prepared.longitudinal=b-a ∧ J.prepared.transverse=2*(cP*w) ∧
        (∀ q∈J.prepared.asVertical.goodParam,
          (∀ j : ℕ,2≤j → j≤N+1 → |iteratedDeriv j Γ q.1|≤P^e*(b-a)^(3-(j:ℤ))) ∧
          |deriv Γ q.1-d (ModerateCorridor.point Γ q)|≤P^e*(b-a)) := by
  obtain ⟨e,hPrep⟩ := prepare_literal_original_moderate_ribbon hDD hCell hHardt hQE hNash hPiece
    hk (ι:=ι) N scalePow ratePow widthPow comparePow radiusPow areaPow framePow packPow
    (fixedWidthNullSide_definable hM (-1)) (fixedWidthNullSide_definable hM 1)
    (nullReferenceRelation_definable hG)
  refine ⟨e,?_⟩
  intro P τ a b w cP T Λ U B Γ E c d v retain l r core X hTall hE hc hU hB p F hM' hG'
    hNorm hCurv hKeep labels rep fixed hMem hComp hModel hPack ref roster amp
  let p' := nullReferenceParameters p w
  have hLeft : SideReadout (fixedWidthNullSide M (-1)) p' l a b := by
    simpa only [l,narrowLeft,neg_one_mul,sub_eq_add_neg] using fixedWidthNullSide_realize hM' (-1) (w:=w)
  have hRight : SideReadout (fixedWidthNullSide M 1) p' r a b := by
    simpa only [r,narrowRight,one_mul] using fixedWidthNullSide_realize hM' 1 (w:=w)
  have he : corridorMid l r = Γ := midpoint_of_narrow_sides Γ w
  have hs := narrow_geometry_exact_scales (show 0<w from by linarith [X.unit_scales.1]) hTall
  have hPrepared := hPrep (v:=v) X hE hc hU hB p' hLeft hRight (nullReferenceRelation_realize hG' w)
    hNorm hCurv hKeep labels rep fixed hMem hComp hModel hPack
  have hRoster : ribbonScalarRoster (p' ∘ Sum.inl) c d (corridorMid l r)
      (nullNormalScalar (p' ∘ Sum.inl) c 0 (ModerateCorridor.point (corridorMid l r) ((a+b)/2,0)))=roster := by
    rw [he]
    rfl
  have hAmplitudes : ribbonScalarBudgets k ratePow P w U (geomLength w (b-a) (1/2)) B=amp := by
    rw [hs.1]
  have hExact : ∃ J : JointRibbonCertificate P Λ (P^(max ratePow comparePow)) e N (a:=a) (b:=b) (w:=w)
      (h:=1/2) (cP:=cP) l r E core c d v retain labels rep fixed roster amp,
      J.prepared.longitudinal=b-a ∧ J.prepared.transverse=2*(cP*w) := by
    dsimp only at hPrepared
    rw [hRoster,hAmplitudes] at hPrepared
    exact hPrepared
  obtain ⟨hJ,hLong,hShort⟩ := hExact
  refine ⟨hJ,?_,?_,hLong,hShort,?_⟩
  · change hJ.prepared.patch.asVertical = _
    rw [hJ.actual_patch,he]
    rfl
  · simpa only [hs.1,hs.2] using ribbon_certificate_scale_agreement hJ.original
  · simpa only [he] using hJ.seed_tall hTall

end

end PaperI.CommonNullAssignment
