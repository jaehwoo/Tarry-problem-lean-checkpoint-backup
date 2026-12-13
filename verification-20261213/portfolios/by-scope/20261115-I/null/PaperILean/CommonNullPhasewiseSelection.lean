import PaperILean.CommonNullLiteralModerate
import PaperILean.CommonNullCommonIndex
import PaperILean.CommonNullUniformShortFamily

/-! One actual route and scale for all original indices after the
first-eligible band assignment. The cap tuple uses the same flow that
produces the padded geometric cap. -/

namespace PaperI.CommonNullAssignment

open Set FirstOrder MeasureTheory MvPolynomial
open scoped ContDiff Matrix.L2OpNorm
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ShortProjectionCaps
open PaperI.ModerateCorridor
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {σ : Type} (G : Set (σ → ℝ)) := (univ : Set ℝ).Definable Language.ring G

theorem original_band_phasewise_route_selection
    (hQQE : PublishedQuantitativeRealQE) (hCell : PublishedFiniteConnectedCover)
    (hHardt : PublishedSemialgebraicHardtTriviality) (hQE : PublishedRealSemialgebraicity)
    {α ι : Type} [Fintype α] [DecidableEq ι]
    {A E : SideGraph α} (hE : RD E)
    (d v : (α → ℝ) → Plane → ℝ) (hD : RD (CorridorBands.fieldGraph d))
    (hD' : RD (selectedFunctionGraph (capOrderedCell E) (fun x => fun _ : Unit =>
      d (x ∘ Sum.inl) (ShortProjectionCaps.planarPoint (x ∘ Sum.inr)))))
    (s D K : ℕ)
    (BF : Finset (MvPolynomial (α ⊕ Fin 4) ℝ)) (hBF : BF.card≤s)
    (hBD : ∀ q∈BF,q.totalDegree≤D)
    (hBgraph : PolynomialSignDetermined BF (ShortProjectionCaps.jointFieldGraph (capOrderedCell E) d v)) :
    ∃ sOut DOut n : ℕ, ∀
    (B : CertificateBandTemplate (α ⊕ Unit))
    {V : ℕ} (hProv : BandedSlotProvenance (scaleBoxFamily A) B V)
    {P m τ M δ Λ ws c CP T U narrowW : ℝ} {C Cf H k : ℕ}
    (hP : 2≤P) (hm : 1≤m) (hτ : 0<τ) (hτm : τ≤m) (hWidth : (P^K)⁻¹*m≤τ)
    (hM : τ+6*m+1<M) (hδ : 0≤δ)
    (hSmall : (P^C*δ)*(2*m)≤Real.log 2) (hSmall₃ : (P^C*δ)*m^3≤1/16)
    (hws : 0<ws) (hc : 0<c) (hc₁ : c≤1/4) (hT : 2≤T)
    (hCert : ∀ p,CertificateBandCertification B (Sum.elim p (fun _ => T))
      (CorridorBands.planeFiber A p) (CorridorBands.planeFiber E p) (d p) ws c CP τ T U)
    (hOpen : ∀ p,IsOpen (CorridorBands.planeFiber E p))
    (hReg : ∀ p q,q∈CorridorBands.planeFiber E p → ContDiffAt ℝ 1 (d p) q)
    (hBound : ∀ p,∃ R,∀ q∈CorridorBands.planeFiber E p,|q.1|≤R ∧ |q.2|≤R)
    (hZ : ∀ p q,q∈CorridorBands.planeFiber A p → |q.2|≤T)
    (frame : (α → ℝ) → Plane → Fin 6 → ℝ) (keep : (α → ℝ) → Plane → Prop)
    (hKeep : ∀ p q,q∈CorridorBands.planeFiber E p → keep p q)
    (hBox : ∀ p q,q∈CorridorBands.planeFiber A p → CertifiedBox P δ M C Cf
      (CorridorBands.planeFiber E p) (d p) (v p) (frame p) q)
    (original : Finset ι) (piece : (α → ℝ) → Fin B.count → Finset ι)
    (rep : (α → ℝ) → ι → Plane) (fixed : ι → Fin 6 → ℝ) (r : (α → ℝ) → ι → AffineMatrix)
    (hPiece : ∀ p j,piece p j⊆original) (hMeas : ∀ i j,MeasurableSet {p | i∈piece p j})
    (hRep : ∀ p j i,i∈piece p j → rep p i∈CorridorBands.planeFiber (actualBandFamily B T j) p)
    (hInv : ∀ p j i,i∈piece p j → IsUnit (originalAffineHomogeneousMatrix (fixed i)).det ∧ IsUnit (r p i).det)
    (hR : ∀ p j i,i∈piece p j → ‖r p i‖≤P^H ∧ ‖(r p i)⁻¹‖≤P^H)
    (hNorm : ∀ p j i,i∈piece p j → originalAffineHomogeneousMatrix (frame p (rep p i)) =
        originalAffineHomogeneousMatrix (fixed i)*r p i)
    (hPack : OriginalPacking original (originalAffineHomogeneousMatrix ∘ fixed) Λ k),
    ∀ j : Fin B.count,
    ∃ route : (α → ℝ) → CertificateRoute,
    ∃ scale : (α → ℝ) → ℝ × ℝ,
      (∀ r,MeasurableSet {p | route p=r}) ∧ Measurable scale ∧
      let G := actualBandFamily B T j
      let J := actualShortFamily G τ
      ∃ flow : projectionDomain J → Plane → ℝ → ℝ,
        (∀ p : projectionDomain J,PhaseCap P m τ Λ K k Cf H sOut DOut n
          (CorridorBands.planeFiber E p.val) (CorridorBands.planeFiber G p.val)
          (d p.val) (v p.val) (keep p.val) (flow p) (piece p.val j) (rep p.val)) ∧
        (∀ p : projectionDomain J,
          let Ω := CorridorBands.planeFiber G p.val
          route p.val=.cap ∧ scale p.val =
            (capLength (project Ω (flow p) '' Ω) m,capWidth m)) ∧
        (∀ p (W : ActualBandedCorridor (CorridorBands.planeFiber G p)
            (CorridorBands.planeFiber E p) (d p) ws c CP τ T U),
          let R := corridorRoute τ (W.b-W.a) W.index
          route p=R ∧ (R≠.cap → scale p=certifiedScaleTag R
            (W.b-W.a) W.w₀ m (flux (corridorResidual (d p) W.left W.right) W.a W.b)
            (literalModerateH c CP W.w₀ τ T W.index) narrowW (0,0,0,0,0))) ∧
        (∀ p a b (Γ : ℝ → ℝ) (k : ResidualIndex), a<b →
          CorridorBands.planeFiber G p=graphArc a b Γ → DifferentiableOn ℝ Γ (Ioo a b) →
          (∀ z∈Ioo a b,smallResidual (transverseResidual Γ (d p) z) k) →
          let R := corridorRoute τ (b-a) (.small k)
          route p=R ∧ (R≠.cap → scale p=certifiedScaleTag R (b-a) 0 m
            (flux (transverseResidual Γ (d p)) a b) (residualHigh CP 0 τ/2) narrowW (0,0,0,0,0))) := by
  classical
  obtain ⟨sOut,DOut,n,hCap⟩ := uniform_short_branch_of_original_band_family hQQE hCell hHardt hQE
    (A:=A) (ι:=ι) hE d v hD' s D K BF hBF hBD hBgraph
  refine ⟨sOut,DOut,n,?_⟩
  intro B V hProv P m τ M δ Λ ws c CP T U narrowW C Cf H k hP hm hτ hτm hWidth hM hδ hSmall hSmall₃
    hws hc hc₁ hT hCert hOpen hReg hBound hZ frame keep hKeep hBox original piece rep fixed r hPiece hMeas
    hRep hInv hR hNorm hPack j
  let G := actualBandFamily B T j
  let J := actualShortFamily G τ
  have hG : RD G := actualBandFamily_definable B T j
  have hShape (p : α → ℝ) :
      CertificateCellShape (CorridorBands.planeFiber G p) (CorridorBands.planeFiber E p) (d p) ws c CP τ T U := by
    rw [actualBandFamily_fiber]
    exact (hCert p).certified j
  have hSub (p : α → ℝ) : CorridorBands.planeFiber G p ⊆ CorridorBands.planeFiber A p := by
    intro q hq
    rw [actualBandFamily_fiber,hProv.exact_slot] at hq
    have h := rankedFiberCell_subset (scaleBoxFamily A) (hProv.slot j).1.val (hProv.slot j).2 hq.1
    exact h.1
  obtain ⟨flow,hCap',cap,hCapBorel,hCapRead⟩ := hCap hG hP hm hτ hτm hWidth hM hδ hSmall hSmall₃
    hOpen hReg hBound hShape hSub frame keep hKeep hBox original (fun p => piece p j) rep fixed r
    (fun p => hPiece p j) (fun i => hMeas i j) (fun p i hi => hRep p j i hi)
    (fun p i hi => hInv p j i hi) (fun p i hi => hR p j i hi)
    (fun p i hi => hNorm p j i hi) hPack
  obtain ⟨route,scale,hr,hs,hCorr,hArc,hShort⟩ := actual_band_borel_literal_scales hQE hHardt hG hD
    (CorridorBands.planeFiber E) (U:=U) hws hc hc₁ hT
    (fun p q hq => hZ p q (hSub p hq)) m narrowW cap hCapBorel
  refine ⟨route,scale,hr,hs,flow,hCap',?_,?_,?_⟩
  · intro p
    have hx := original_short_family_scope hShape hSub p
    have hCon : IsConnected (CorridorBands.planeFiber G p.val) := hx.1 ▸ hx.2.2.1
    have hSpan : heightSpan (CorridorBands.planeFiber G p.val)<τ := hx.1 ▸ hx.2.2.2
    obtain ⟨hroute,hscale⟩ := hShort p.val (hCon.nonempty.image Prod.snd) hSpan
    rw [hCapRead p] at hscale
    exact ⟨hroute,hscale⟩
  · intro p W
    obtain ⟨hroute,hscale⟩ := hCorr p W
    refine ⟨hroute,?_⟩
    intro hn
    rw [hscale]
    generalize he : corridorRoute τ (W.b-W.a) W.index = R at *
    cases R with
    | cap => exact (hn rfl).elim
    | verticalRibbon => rfl
    | transverseCollar => rfl
    | moderateRibbon => rfl
  · intro p a b Γ k hab hCell hΓ hk
    obtain ⟨hroute,hscale⟩ := hArc p a b Γ k hab hCell hΓ hk
    refine ⟨hroute,?_⟩
    intro hn
    rw [hscale]
    generalize he : corridorRoute τ (b-a) (.small k) = R at *
    cases R with
    | cap => exact (hn rfl).elim
    | verticalRibbon => rfl
    | transverseCollar => rfl
    | moderateRibbon => rfl

end

end PaperI.CommonNullAssignment
