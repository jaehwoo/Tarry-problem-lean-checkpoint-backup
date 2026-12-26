import QuarticCatalogue
import CurveNet

/-! II5145–5165. Use the prepared fine catalogue at fixed shape.
The two remaining coefficient inputs are on the very same assignment.
The price is fixed before the physical family, bin, and subcollection. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection
open scoped Classical
namespace PaperII.Quartic

theorem sampled_moment
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (m r a b v s d₀ : ℕ) (τ β : ℝ) (Z : Agenda 4)
    (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a)
    (hsmall : (a+1)*dimension 4 + d₀*36 ≤ s)
    (p η : ℝ) (hp : (chi 4 : ℝ)+3 < p) (hη : 0 < η)
    (hs : (1+η)*(p-1) < surfaceExponent 4) :
    ∃ T : Parameters 4, ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → ∃ C : ℝ, ∃ u w : ℕ, 0 < C ∧
      ∀ {L θ : ℝ} {hL : 0 < L} (d : CoarseShapeIndex L hL)
        (N : FineShapeIndex L 1 θ d.val → Finset ↥rotationGroup3)
        (γ : ℝ) (hγ : 0 < γ) (X : Set PhysicalSpace) (hX : Bornology.IsBounded X)
        (S : Set (CoefficientSpace 4)) (sel : CoefficientSpace 4 → CoarseAffineIndex L θ hL → Prop)
        (P Λ : ℝ), 2 ≤ P → 0 ≤ Λ → 0 < θ → θ ≤ 1 →
      Incidence.PreparedAt d N γ hγ X hX S sel P Λ →
      let J := fineAffineCatalogue L 1 θ d.val hL N γ hγ X hX
      let ε := RQBins.scaled (d.val 0) 2
      let ℓ := RQBins.bigScale (δ:=d.val 0) (l:=2)
      let c := fun j : ↥J => coarseIndexCenter L θ hL γ ⟨d,j.val⟩
      let B := fun j : ↥J => (coarseIndexFrame L θ hL ⟨d,j.val⟩).val
      ∃ (F : Charts T r a P ε) (A : Universal F (P^a))
        (q : ↥J → RQBins.Bin ε) (g : ↥J → Gp) (H : ↥J → Matrix (Fin 3) (Fin 3) ℝ),
        Result T Z r (m-1) a b v 24 τ β P ε F A ∧
        (∀ j, IncFrame.Data (ℓ (q j)) (c j) (B j) (g j) (H j)) ∧
        BinPacking q g Finset.univ Λ 24 ∧
        (LongNets A q ℓ g P (budget P (d.val 0)) T.volumePower τ β (m-1) d₀ s →
        ∀ i : RQBins.Bin ε,
        let mask := fun Y j => q j = i ∧ sel Y ⟨d,j.val⟩
        let high := fun Y j => (P^a)⁻¹ ≤ augmentedOrbitSingularValues 4
          (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)) 4
        Surface c B (fun Y j => mask Y j ∧ ¬ high Y j) S t (budget P (d.val 0)) Λ →
        ∀ sub : CoefficientSpace 4 → ↥J → Prop, (∀ Y ∈ S, ∀ j, sub Y j → mask Y j) →
        Incidence.Estimate (vol B) sub S p
          (price C u w p P Λ (d.val 0) (d.val 1) (middleLoss 4 ((1+η)*(p-1))))) := by
  obtain ⟨T,t₀,h⟩ := catalogue_moment hCAD hCell hQE m r a b v s τ β Z hm hr ha p η hp hη hs
  refine ⟨T,t₀,?_⟩
  intro t ht
  obtain ⟨C,u,w,hC,hu⟩ := h t ht
  refine ⟨C,u,w,hC,?_⟩
  intro L θ hL d N γ hγ X hX S sel P Λ hP hΛ hθ hθ' hprep J ε ℓ c B
  obtain ⟨F,A,q,g,H,hres,hf,hpack,hmo⟩ :=
    hu d N γ hγ X hX S sel P Λ hP hΛ hθ hθ' hprep
  refine ⟨F,A,q,g,H,hres,hf,hpack,?_⟩
  intro hnets
  have hd := (coarseDyadicShapes_admissible L hL d.val d.property).2.2 0
  exact hmo (net_tails q ℓ g hP (budget_ge hP hd.1 hd.2.2) hsmall hres.fixed hnets)

#print axioms sampled_moment
end PaperII.Quartic
