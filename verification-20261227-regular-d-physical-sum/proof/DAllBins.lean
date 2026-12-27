import DBinMajorant

/-! II791–801. The predicate on the original fine labels is fixed by the
same preparation that supplies the counts and the coefficient volumes. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open scoped Classical ENNReal
namespace PaperII.DChart

def Realizes (T : Parameters 4) (m r a b v l E s : ℕ) (τ β : ℝ)
      {L θ : ℝ} {hL : 0 < L} (d : CoarseShapeIndex L hL)
        (N : FineShapeIndex L 1 θ d.val → Finset ↥rotationGroup3)
        (γ : ℝ) (hγ : 0 < γ) (X : Set PhysicalSpace) (hX : Bornology.IsBounded X)
        (S : Set (CoefficientSpace 4)) (sel : CoefficientSpace 4 → CoarseAffineIndex L θ hL → Prop)
        (P Λ : ℝ)
        (e : CoefficientSpace 4 → ↥(fineAffineCatalogue L 1 θ d.val hL N γ hγ X hX) → Prop) : Prop :=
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
        ∀ Y j, e Y j ↔ sel Y ⟨d,j.val⟩ ∧
          (P^a)⁻¹ ≤ augmentedOrbitSingularValues 4
            (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)) 4 ∧
          dBranch A (ℓ (q j)) (g j) Y

theorem all_bins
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
      let B := fun j : ↥J => (coarseIndexFrame L θ hL ⟨d,j.val⟩).val
      ∃ e : CoefficientSpace 4 → ↥J → Prop,
        Realizes T m r a b v l E s τ β d N γ hγ X hX S sel P Λ e ∧
        (∀ Y j, e Y j → sel Y ⟨d,j.val⟩) ∧
        ∀ sub : CoefficientSpace 4 → ↥J → Prop, (∀ Y ∈ S, ∀ j, sub Y j → e Y j) →
          Dominated (vol B) sub S p (price C u w p P Λ (d.val 0) (d.val 1)
            (middleLoss 4 ((1+η)*(p-1)))) := by
  obtain ⟨T,C,u,w,l,E,s,hC,H⟩ := allocated_majorant hCAD hCell hQE m r a b v τ β hm hr ha p η hp hη hs
  have h1 := (physical_powers 4 p η hp hη hs).1
  refine ⟨T,C,rqA u p,rqB w p,l,E,s,hC,?_⟩
  intro L θ hL d N γ hγ X hX S sel P Λ hP hΛ hθ hθ' hprep J B
  obtain ⟨F,A,q,g,G,hres,hf,hpack,hcount,hcut,hcov,hvol,hbin⟩ :=
    H d N γ hγ X hX S sel P Λ hP hΛ hθ hθ' hprep
  let ℓ := RQBins.bigScale (δ:=d.val 0) (l:=2)
  let e := fun Y (j : ↥J) => sel Y ⟨d,j.val⟩ ∧
    (P^a)⁻¹ ≤ augmentedOrbitSingularValues 4
      (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)) 4 ∧
    dBranch A (ℓ (q j)) (g j) Y
  refine ⟨e,⟨F,A,q,g,G,hres,hf,hpack,hcount,hcut,hcov,hvol,fun _ _ => Iff.rfl⟩,
    fun _ _ h => h.1,?_⟩
  intro sub hsub
  have hd := (coarseDyadicShapes_admissible L hL d.val d.property).2.2
  have hv (j : ↥J) : 0 ≤ vol B j := abs_nonneg _
  refine dom_mono hv (rq_cost u w h1 hC.le hP hΛ (hd 0).1 (hd 0).2.2 (hd 1).1 q) ?_
  have hn : 0 ≤ 1 + Real.log P + Real.log (d.val 0)⁻¹ :=
    zero_le_one.trans (lg_one hP (hd 0).1 (hd 0).2.2)
  have hd₂ := (hd 1).1
  have h0 : 0 < P := by linarith
  refine join_bins h1 (by unfold price; positivity) q _ hv sub ?_
  intro i _
  exact hbin i _ (fun Y hY j h => ⟨h.1,hsub Y hY j h.2⟩)

#print axioms all_bins
end PaperII.DChart
