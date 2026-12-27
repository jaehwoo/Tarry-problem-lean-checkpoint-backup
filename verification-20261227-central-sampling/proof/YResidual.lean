import YCentral

/-! II871–881 and II1054–1059. All residual regular labels of the common
preparation. Counts, packing and weight identities refer to precisely
the same representatives as the coefficient estimate. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperI.ChartSelection
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic PaperII.DChart
open PaperII.FChart (chartPart short_event envelope residualBin)
open scoped Classical
namespace PaperII.YChart.Swap
open PaperII.AChart (choose_cutoff agenda_catalogue)
open PaperII.FChart (choose_accuracy)

def ResidualCatalogue (hQE : PublishedRealSemialgebraicity) (m r a : ℕ) (ha : 1 ≤ a) (τ β : ℝ) : Prop :=
  ∃ b₀ : ℕ, ∀ b ≥ b₀, ∃ v₀ : ℕ, ∀ v ≥ v₀, ∃ T : Parameters 4, ∃ c E s : ℕ,
      T.rank = ChartSelection.normalRank hQE 4 a ha ∧ Reuse.SharpBound T r a b v ∧
      0 < T.width ∧ a ≤ T.rank ∧ T.rank ≤ T.grid ∧
      0 ≤ T.volumePower ∧ 0 ≤ T.pooledPower ∧ b ≤ v ∧
      (∀ P : ℝ, 2 ≤ P → (P^b)⁻¹ ≤ (margin 4 (P^T.rank))^4 / 4096) ∧
      (∀ P : ℝ, 2 ≤ P → (P^v)⁻¹ ≤ margin 4 (P^a) / 8) ∧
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
          coefficientMeasure 4 (rqPart A q ℓ g S sub j e) ≤
            ENNReal.ofReal ((P * (1+Real.log P+Real.log (d.val 0)⁻¹))^s *
              ((2:ℝ)^e)^(-(36:ℝ)))) ∧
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


theorem residual_catalogue
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (m r a : ℕ) (τ β : ℝ) (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a) :
    ResidualCatalogue hQE m r a ha τ β := by
  have hcat := ordinary_catalogue (fun _ _ _ _ _ => ∅) hCAD hCell hQE m r a τ β hm hr ha
    (fun T b v e => central_long hQE T r a b v e hr ha)
  obtain ⟨b₀,hb⟩ := hcat
  refine ⟨b₀,?_⟩
  intro b h
  obtain ⟨v₀,hv⟩ := hb b h
  refine ⟨v₀,?_⟩
  intro v h'
  obtain ⟨T,c,E,s,_,_,hfix,hsharp,hw,h₁,h₂,h₃,h₄,hbv,hcut,hacc,hres⟩ := hv v h'
  refine ⟨T,c,E,s,hfix,hsharp,hw,h₁,h₂,h₃,h₄,hbv,hcut,hacc,?_⟩
  intro L θ hL d N γ hγ X hX S sel P Λ hP hΛ hθ hθ' hsel J ε ℓ
  obtain ⟨F,A,q,g,B,hR,hcnt,hdata,hpack,hvol,hrest⟩ :=
    hres d N γ hγ X hX S sel P Λ hP hΛ hθ hθ' hsel
  refine ⟨F,A,q,g,B,hR,hcnt,hdata,hpack,?_,hrest⟩
  intro sub j e
  have he := hvol sub j e
  dsimp only at he
  rw [MeasureTheory.measure_empty,add_zero] at he
  exact he

#print axioms residual_catalogue
end PaperII.YChart.Swap

