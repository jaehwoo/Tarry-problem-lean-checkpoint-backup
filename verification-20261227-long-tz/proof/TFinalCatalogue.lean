import TLevelBound

/-! Choose the accuracy exponent before the common preparation.
The level estimate and the original catalogue counts hold on one
allocation, uniformly over further restrictions of the event. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperI.ChartSelection
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic PaperII.DChart
open scoped Classical
namespace PaperII.FChart

def BoundCatalogue (m r a b : ℕ) (τ β : ℝ) : Prop :=
  ∃ v₀ : ℕ, ∀ v ≥ v₀, ∃ T : Parameters 4, ∃ c E s : ℕ, 0 < T.width ∧ a ≤ T.rank ∧ T.rank ≤ T.grid ∧
      0 ≤ T.volumePower ∧ 0 ≤ T.pooledPower ∧
      ∀ {L θ : ℝ} {hL : 0 < L} (d : CoarseShapeIndex L hL)
        (N : FineShapeIndex L 1 θ d.val → Finset ↥rotationGroup3)
        (γ : ℝ) (hγ : 0 < γ) (X : Set PhysicalSpace) (hX : Bornology.IsBounded X)
        (S : Set (CoefficientSpace 4)) (sel : CoefficientSpace 4 → CoarseAffineIndex L θ hL → Prop)
        (P Λ : ℝ), 2 ≤ P → 0 ≤ Λ → 0 < θ → θ ≤ 1 →
      Incidence.PreparedAt d N γ hγ X hX S sel P Λ →
      let J := fineAffineCatalogue L 1 θ d.val hL N γ hγ X hX
      let ε := RQBins.scaled (d.val 0) 2
      let ℓ := RQBins.bigScale (δ:=d.val 0) (l:=2)
      ∃ (F : Charts T r a P ε) (A : Universal F (P^a))
        (q : ↥J → RQBins.Bin ε) (g : ↥J → Gp) (B : ↥J → Matrix (Fin 3) (Fin 3) ℝ),
        Result T (jointAgenda 4) r (m-1) a b v 24 τ β P ε F A ∧
        BinCounts (ρ := RQBins.Bin ε) A P (d.val 0) 24 T.piecePower c ∧
        (∀ j, IncFrame.Data (ℓ (q j)) (coarseIndexCenter L θ hL γ ⟨d,j.val⟩)
          (coarseIndexFrame L θ hL ⟨d,j.val⟩).val (g j) (B j)) ∧
        BinPacking q g Finset.univ Λ 24 ∧
        (∀ (sub : CoefficientSpace 4 → ↥J → Prop) (j : ↥J) (e : ℕ),
          let V := chartPart A q ℓ g S sub j e
          coefficientMeasure 4 (rqPart A q ℓ g S sub j e) ≤
            ENNReal.ofReal (P^s * ((2:ℝ)^e)^(-(36:ℝ))) +
              coefficientMeasure 4 (V .A) + coefficientMeasure 4 (V .Ty)) ∧
        let Z := fun (Y : CoefficientSpace 4) i => FollowLabel.diagonalState (ℓ i) Y
        let x := fun Y j => input (Z Y (q j)) (g j)
        let R := fun Y j => envelope ((P^a)⁻¹) (P^T.rank) ((P^b)⁻¹)
          (augmentedPullback (Z Y (q j)) (g j))
        let I := fun Y => Finset.univ.filter (fun j : ↥J => sel Y ⟨d,j.val⟩ ∧ R Y j)
        (∀ Y l j, receiveBin A q (x Y) l j →
          1 ≤ GlobalChart.length l.2 ∧ GlobalChart.length l.2 ≤ P^E / d.val 1) ∧
        (∀ Y ∈ S, ∀ j : ↥J, sel Y ⟨d,j.val⟩ →
          AugmentedTranslationStopped P (augmentedPullback (Z Y (q j)) (g j)) ∧
          (R Y j ↔ ∃! l, residualBin A q (x Y) l j)) ∧
        (∀ Y l, (((I Y).filter (residualBin A q (x Y) l)).card : ℝ) ≤
          P^T.piecePower * Λ * GlobalChart.length l.2) ∧
        (∀ e, let H := {l : RQBins.Bin ε × Piece F | level l.2 = e ∧
          ∃ Y j, j ∈ I Y ∧ residualBin A q (x Y) l j}
          H.Finite ∧ (H.ncard : ℝ) ≤ P^c * (1+Real.log P+Real.log (d.val 0)⁻¹)^c) ∧
        ∀ Y ∈ S, ∃ D : Finset (RQBins.Bin ε × Piece F),
          (∀ l, l ∈ D ↔ ∃ j ∈ I Y, residualBin A q (x Y) l j) ∧
          ∀ {M : Type} [AddCommMonoid M] (W : ↥J → M),
            ∑ j ∈ I Y, W j = ∑ l ∈ D, ∑ j ∈ (I Y).filter (residualBin A q (x Y) l), W j

theorem bound_catalogue
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (m r a b : ℕ) (τ β : ℝ) (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a)
    (hlong : ∀ (T : Parameters 4) (v : ℕ), a ≤ T.rank → 0 ≤ T.width →
      (∀ P : ℝ, 2 ≤ P → (P^v)⁻¹ ≤ ChartSelection.margin 4 (P^a) / 8) →
      LongBound T r a v) : BoundCatalogue m r a b τ β := by
  obtain ⟨v₀,hacc⟩ := choose_accuracy a
  refine ⟨v₀,?_⟩
  intro v hv
  obtain ⟨T,c,E,hw,h1,h2,h3,h4,hcat⟩ :=
    agenda_catalogue (jointAgenda 4) hCAD hCell hQE m r a b v τ β hm hr ha
  obtain ⟨s,hs⟩ := combined_levels T hw.le r (m-1) a b v hr τ β
    (hlong T v h1 hw.le (hacc v hv))
  refine ⟨T,c,E,s,hw,h1,h2,h3,h4,?_⟩
  intro L θ hL d N γ hγ X hX S sel P Λ hP hΛ hθ hθ1 hprep J ε ℓ
  obtain ⟨F,A,q,g,B,hres,hcnt,hf,hpack,hrest⟩ :=
    hcat d N γ hγ X hX S sel P Λ hP hΛ hθ hθ1 hprep
  exact ⟨F,A,q,g,B,hres,hcnt,hf,hpack,fun sub j e => hs q ℓ g S sub j e hP hres,hrest⟩

#print axioms bound_catalogue
end PaperII.FChart
