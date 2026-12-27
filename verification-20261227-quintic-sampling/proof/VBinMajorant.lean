import VMajorant
import VAnchorTails
import VBranch

/-! II1092–1104 and II1154. On the actual prepared catalogue, any selected
subcollection belonging to the allocated d branch in a fixed RQ bin
obeys the quintic incidence estimate. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection
open PaperII.Quartic (budget budget_ge lg lg_one double_cost)
open scoped Classical ENNReal
namespace PaperII.VChart

def AnchorEstimate : Prop :=
  ∀ (T : Parameters 5), 0 ≤ T.width → ∀
    (r m a b v : ℕ) (τ β : ℝ), 1 ≤ r →
    ∃ s : ℕ, ∀ {κ ρ : Type} {P Q δ : ℝ} {F : Charts T r a P δ} {A : Universal F (P^a)}
      (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
      (S : Set (CoefficientSpace 5)) (sub : CoefficientSpace 5 → κ → Prop) (j : κ),
      2 ≤ P → P ≤ Q → Result T (DChart.mixedAgenda 5) r m a b v 24 τ β P δ F A →
      (∀ Y ∈ S, sub Y j → dBranch A (ℓ (q j)) (g j) Y) →
      ∀ e : ℕ, coefficientMeasure 5 (rqPart A q ℓ g S sub j e) ≤
        ENNReal.ofReal (Q^s * ((2:ℝ)^e)^(-(89:ℝ)))

theorem allocated_majorant (tail : AnchorEstimate)
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (m r a b v : ℕ) (τ β : ℝ)
    (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a)
    (p η : ℝ) (hp : (chi 5 : ℝ)+3 < p) (hη : 0 < η)
    (hs : (1+η)*(p-1) < 89) :
    ∃ T : Parameters 5, ∃ C : ℝ, ∃ u w l E s : ℕ, 0 < C ∧
      ∀ {L θ : ℝ} {hL : 0 < L} (d : CoarseShapeIndex L hL)
        (N : FineShapeIndex L 1 θ d.val → Finset ↥rotationGroup3)
        (γ : ℝ) (hγ : 0 < γ) (X : Set PhysicalSpace) (hX : Bornology.IsBounded X)
        (S : Set (CoefficientSpace 5)) (sel : CoefficientSpace 5 → CoarseAffineIndex L θ hL → Prop)
        (P Λ : ℝ), 2 ≤ P → 0 ≤ Λ → 0 < θ → θ ≤ 1 →
      Incidence.PreparedAt d N γ hγ X hX S sel P Λ →
      let J := fineAffineCatalogue L 1 θ d.val hL N γ hγ X hX
      let ε := RQBins.scaled (d.val 0) 2
      let ℓ := RQBins.bigScale (δ:=d.val 0) (l:=2)
      let c := fun j : ↥J => coarseIndexCenter L θ hL γ ⟨d,j.val⟩
      let B := fun j : ↥J => (coarseIndexFrame L θ hL ⟨d,j.val⟩).val
      ∃ (F : Charts T r a P ε) (A : Universal F (P^a))
        (q : ↥J → RQBins.Bin ε) (g : ↥J → Gp) (H : ↥J → Matrix (Fin 3) (Fin 3) ℝ),
        Result T (DChart.mixedAgenda 5) r (m-1) a b v 24 τ β P ε F A ∧
        (∀ j, IncFrame.Data (ℓ (q j)) (c j) (B j) (g j) (H j)) ∧
        BinPacking q g Finset.univ Λ 24 ∧
        BinCounts (ρ := RQBins.Bin ε) A P (d.val 0) 24 T.piecePower l ∧
        (∀ Y i j, assigned A q ℓ g Y i j → GlobalChart.length i.2 ≤ P^E / d.val 1) ∧
        (∀ Y ∈ S, ∀ j : ↥J, sel Y ⟨d,j.val⟩ →
          AugmentedTranslationStopped P (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)) ∧
          ((P^a)⁻¹ ≤ augmentedOrbitSingularValues 5
            (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)) 4 →
            ∃! i, assigned A q ℓ g Y i j)) ∧
        (∀ (sub : CoefficientSpace 5 → ↥J → Prop) (j : ↥J),
          (∀ Y ∈ S, sub Y j → dBranch A (ℓ (q j)) (g j) Y) →
          ∀ e : ℕ, coefficientMeasure 5 (rqPart A q ℓ g S sub j e) ≤
            ENNReal.ofReal ((budget P (d.val 0))^s * ((2:ℝ)^e)^(-(89:ℝ)))) ∧
        ∀ i : RQBins.Bin ε,
        let high := fun Y j => (P^a)⁻¹ ≤ augmentedOrbitSingularValues 5
          (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)) 4
        ∀ sub : CoefficientSpace 5 → ↥J → Prop,
          (∀ Y ∈ S, ∀ j, sub Y j → q j = i ∧ sel Y ⟨d,j.val⟩ ∧ high Y j ∧
            dBranch A (ℓ (q j)) (g j) Y) →
        Dominated (vol B) sub S p
          (price C u w p P Λ (d.val 0) (d.val 1) (middleLoss 5 ((1+η)*(p-1)))) := by
  obtain ⟨T,l,E,hw,_,_,_,_,hcat⟩ :=
    catalogue_assignment hCAD hCell hQE 5 m r a b v τ β (DChart.mixedAgenda 5) (by decide) hm hr ha
  obtain ⟨s,hvol⟩ := tail T hw.le r (m-1) a b v τ β hr
  obtain ⟨t₀,hmo⟩ := branch_majorant p η hp hη hs
  let t := t₀ + T.piecePower + l + E + ((s) + 3*chi 5)
  obtain ⟨C,u,w,hC,hu⟩ := hmo t (by unfold t; omega)
  refine ⟨T,C,u,w,l,E,s,hC,?_⟩
  intro L θ hL d N γ hγ X hX S sel P Λ hP hΛ hθ hθ' hprep J ε ℓ c B
  have hd := (coarseDyadicShapes_admissible L hL d.val d.property).2.2
  have hPQ := budget_ge hP (hd 0).1 (hd 0).2.2
  have hQ := hP.trans hPQ
  obtain ⟨F,A,q,g,H,hr',hcount,hf,hpack,hcut,hcov⟩ :=
    hcat d N γ hγ X hX S sel P Λ hP hθ hθ' hprep
  refine ⟨F,A,q,g,H,hr',hf,hpack,hcount,hcut,hcov,?_,?_⟩
  · exact fun sub j => hvol q ℓ g S sub j hP hPQ hr'
  intro i high sub hsub
  have hb' (j) : (B j).det ≠ 0 := (coarseIndexFrame L θ hL ⟨d,j.val⟩).property.ne'
  refine hu P Λ _ _ hP hΛ (hd 0).1 (hd 0).2.2 (hd 1).1 (hd 1).2.2
    c B H (fun j => ℓ (q j)) g sub S hb' hf ?_ ?_
  · intro Y hY j hj
    exact (hcov Y hY j (hsub Y hY j hj).2.1).1
  · refine regular_levels A q ℓ g hP hΛ (hd 0).1 (hd 0).2.2
      hcount hpack (by unfold t; omega) (by unfold t; omega)
      ?_ ?_
    · intro Y hY j hj
      obtain ⟨_,hs',hh,_⟩ := hsub Y hY j hj
      exact ((hcov Y hY j hs').2 hh).exists
    · refine assigned_tails (s:=s) A q ℓ g S sub hf hQ (by unfold t; omega) ?_
      intro j n _
      exact hvol q ℓ g S sub j hP hPQ hr' (fun Y hY hj => (hsub Y hY j hj).2.2.2) n

#print axioms allocated_majorant
end PaperII.VChart
