import DMajorant

/-! II790–870. On the actual prepared catalogue, any selected
subcollection belonging to the allocated d branch in a fixed RQ bin
obeys the quartic incidence estimate. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open scoped Classical ENNReal
namespace PaperII.DChart

theorem allocated_majorant
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (m r a b v : ℕ) (τ β : ℝ)
    (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a)
    (p η : ℝ) (hp : (chi 4 : ℝ)+3 < p) (hη : 0 < η)
    (hs : (1+η)*(p-1) < surfaceExponent 4) :
    ∃ T : Parameters 4, ∃ C : ℝ, ∃ u w l E s : ℕ, 0 < C ∧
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
        Result T (mixedAgenda 4) r (m-1) a b v 24 τ β P ε F A ∧
        (∀ j, IncFrame.Data (ℓ (q j)) (c j) (B j) (g j) (H j)) ∧
        BinPacking q g Finset.univ Λ 24 ∧
        BinCounts (ρ := RQBins.Bin ε) A P (d.val 0) 24 T.piecePower l ∧
        (∀ Y i j, assigned A q ℓ g Y i j → GlobalChart.length i.2 ≤ P^E / d.val 1) ∧
        (∀ Y ∈ S, ∀ j : ↥J, sel Y ⟨d,j.val⟩ →
          AugmentedTranslationStopped P (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)) ∧
          ((P^a)⁻¹ ≤ augmentedOrbitSingularValues 4
            (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)) 4 →
            ∃! i, assigned A q ℓ g Y i j)) ∧
        (∀ (sub : CoefficientSpace 4 → ↥J → Prop) (j : ↥J),
          (∀ Y ∈ S, sub Y j → dBranch A (ℓ (q j)) (g j) Y) →
          ∀ e : ℕ, coefficientMeasure 4 (rqPart A q ℓ g S sub j e) ≤
            ENNReal.ofReal ((budget P (d.val 0))^s * ((2:ℝ)^e)^(-(36:ℝ)))) ∧
        ∀ i : RQBins.Bin ε,
        let high := fun Y j => (P^a)⁻¹ ≤ augmentedOrbitSingularValues 4
          (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)) 4
        ∀ sub : CoefficientSpace 4 → ↥J → Prop,
          (∀ Y ∈ S, ∀ j, sub Y j → q j = i ∧ sel Y ⟨d,j.val⟩ ∧ high Y j ∧
            dBranch A (ℓ (q j)) (g j) Y) →
        Dominated (vol B) sub S p
          (price C u w p P Λ (d.val 0) (d.val 1) (middleLoss 4 ((1+η)*(p-1)))) := by
  obtain ⟨T,l,E,hw,_,_,_,_,hcat⟩ :=
    catalogue_assignment hCAD hCell hQE 4 m r a b v τ β (mixedAgenda 4) (by decide) hm hr ha
  obtain ⟨s,hvol⟩ := allocated_tail T hw.le r (m-1) a b v hr τ β
  obtain ⟨t₀,hmo⟩ := branch_majorant p η hp hη hs
  let t := t₀ + T.piecePower + l + E + ((s) + 3*chi 4)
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
  · refine regular_ordinary A q ℓ g hP hΛ (hd 0).1 (hd 0).2.2 (hd 1).1
      hcount hpack (by unfold t; omega) (by unfold t; omega)
      (b:=E) (by unfold t; omega) hcut ?_ ?_
    · intro Y hY j hj
      obtain ⟨_,hs',hh,_⟩ := hsub Y hY j hj
      exact ((hcov Y hY j hs').2 hh).exists
    · refine assigned_tails (s:=s) A q ℓ g S sub hf hQ (by unfold t; omega) ?_
      intro j n _
      exact hvol q ℓ g S sub j hP hPQ hr' (fun Y hY hj => (hsub Y hY j hj).2.2.2) n

#print axioms allocated_majorant
end PaperII.DChart
