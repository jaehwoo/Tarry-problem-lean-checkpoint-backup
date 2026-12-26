import QuarticMoment
import CurveTails

/-! II5145–5165. Use the prepared fine catalogue at fixed shape.
The two remaining coefficient inputs are on the very same assignment.
The price is fixed before the physical family, bin, and subcollection. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection
open scoped Classical
namespace PaperII.Quartic

theorem catalogue_moment
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (m r a b v s : ℕ) (τ β : ℝ) (Z : Agenda 4)
    (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a)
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
        (FixedTails A q ℓ g (budget P (d.val 0)) s →
        ∀ i : RQBins.Bin ε,
        let mask := fun Y j => q j = i ∧ sel Y ⟨d,j.val⟩
        let high := fun Y j => (P^a)⁻¹ ≤ augmentedOrbitSingularValues 4
          (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)) 4
        Surface c B (fun Y j => mask Y j ∧ ¬ high Y j) S t (budget P (d.val 0)) Λ →
        ∀ sub : CoefficientSpace 4 → ↥J → Prop, (∀ Y ∈ S, ∀ j, sub Y j → mask Y j) →
        Incidence.Estimate (vol B) sub S p
          (price C u w p P Λ (d.val 0) (d.val 1) (middleLoss 4 ((1+η)*(p-1))))) := by
  obtain ⟨T,l,E,_,_,_,_,_,hcat⟩ :=
    catalogue_assignment hCAD hCell hQE 4 m r a b v τ β Z (by decide) hm hr ha
  obtain ⟨t₀,hmo⟩ := moment p η hp hη hs
  refine ⟨T,t₀ + T.piecePower + l + E + (s + 3*chi 4),?_⟩
  intro t ht
  obtain ⟨C,u,w,hC,hu⟩ := hmo t (by omega)
  refine ⟨C,u,w,hC,?_⟩
  intro L θ hL d N γ hγ X hX S sel P Λ hP hΛ hθ hθ' hprep J ε ℓ c B
  have hd := (coarseDyadicShapes_admissible L hL d.val d.property).2.2
  have hQ := hP.trans (budget_ge hP (hd 0).1 (hd 0).2.2)
  obtain ⟨F,A,q,g,H,hr',hcount,hf,hpack,hcut,hcov⟩ :=
    hcat d N γ hγ X hX S sel P Λ hP hθ hθ' hprep
  refine ⟨F,A,q,g,H,hr',hf,hpack,?_⟩
  intro hfix i mask high hsurf sub hsub
  let reg := fun Y j => mask Y j ∧ high Y j
  let surf := fun Y j => mask Y j ∧ ¬ high Y j
  have hb' (j) : (B j).det ≠ 0 := (coarseIndexFrame L θ hL ⟨d,j.val⟩).property.ne'
  apply hu P Λ _ _ hP hΛ (hd 0).1 (hd 0).2.2 (hd 1).1 (hd 1).2.2
    c B H (fun j => ℓ (q j)) g sub reg surf S hb' hf _ _ _ hsurf
  · intro Y hY j hj
    exact (hcov Y hY j (hj.elim (fun z => z.1.2) (fun z => z.1.2))).1
  · intro Y hY j hj
    exact (em (high Y j)).imp (fun h => ⟨hsub Y hY j hj,h⟩) (fun h => ⟨hsub Y hY j hj,h⟩)
  · refine regular_ordinary A q ℓ g hP hΛ (hd 0).1 (hd 0).2.2 (hd 1).1
      hcount hpack (by omega) (by omega) (b:=E) (by omega) hcut ?_ ?_
    · intro Y hY j hj
      exact ((hcov Y hY j hj.1.2).2 hj.2).exists
    · exact fixed_tails A q ℓ g hf hQ (by omega) hfix (fun _ _ _ _ z hz => ⟨z,hz,rfl⟩)

#print axioms catalogue_moment
end PaperII.Quartic
