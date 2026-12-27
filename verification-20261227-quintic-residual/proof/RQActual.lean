import RQPrinted
import RQHeight
import RQYCentral

/-! II1161–1170 and II1275–1279. All residual regular labels of the common
preparation. Counts, packing and weight identities refer to precisely
the same representatives as the coefficient estimate. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperI.ChartSelection
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic PaperII.VChart
open PaperII.RFChart (chartPart short_event envelope residualBin)
open scoped Classical
namespace PaperII.RYChart.Swap
open PaperII.RAChart (choose_cutoff agenda_catalogue)
open PaperII.RFChart (choose_accuracy)

def ResidualCatalogue (hQE : PublishedRealSemialgebraicity) (m r a : ℕ) (ha : 1 ≤ a) (τ β : ℝ) : Prop :=
  ∃ b₀ : ℕ, ∀ b ≥ b₀, ∃ v₀ : ℕ, ∀ v ≥ v₀, ∃ T : Parameters 5, ∃ c E s : ℕ,
      T.rank = ChartSelection.normalRank hQE 5 a ha ∧ Reuse.SharpBound T r a b v ∧
      0 < T.width ∧ a ≤ T.rank ∧ T.rank ≤ T.grid ∧
      0 ≤ T.volumePower ∧ 0 ≤ T.pooledPower ∧ b ≤ v ∧
      (∀ P : ℝ, 2 ≤ P → (P^b)⁻¹ ≤ (margin 5 (P^T.rank))^4 / 4096) ∧
      (∀ P : ℝ, 2 ≤ P → (P^v)⁻¹ ≤ margin 5 (P^a) / 8) ∧
      ∀ {L θ : ℝ} {hL : 0 < L} (d : CoarseShapeIndex L hL)
        (N : FineShapeIndex L 1 θ d.val → Finset ↥rotationGroup3)
        (γ : ℝ) (hγ : 0 < γ) (X : Set PhysicalSpace) (hX : Bornology.IsBounded X)
        (S : Set (CoefficientSpace 5)) (sel : CoefficientSpace 5 → CoarseAffineIndex L θ hL → Prop)
        (P Λ : ℝ), 2 ≤ P → 0 ≤ Λ → 0 < θ → θ ≤ 1 →
      Incidence.PreparedAt d N γ hγ X hX S sel P Λ →
      let J := fineAffineCatalogue L 1 θ d.val hL N γ hγ X hX
      let ε := RQBins.scaled (d.val 0) 2
      let ℓ := RQBins.bigScale (δ:=d.val 0) (l:=2)
      ∃ (F : Charts T r a P ε) (A : Universal F (P^a))
        (q : ↥J → RQBins.Bin ε) (g : ↥J → Gp) (B : ↥J → Matrix (Fin 3) (Fin 3) ℝ),
        Result T (jointAgenda 5) r (m-1) a b v 24 τ β P ε F A ∧
        BinCounts (ρ := RQBins.Bin ε) A P (d.val 0) 24 T.piecePower c ∧
        (∀ j, IncFrame.Data (ℓ (q j)) (coarseIndexCenter L θ hL γ ⟨d,j.val⟩)
          (coarseIndexFrame L θ hL ⟨d,j.val⟩).val (g j) (B j)) ∧
        BinPacking q g Finset.univ Λ 24 ∧
        (∀ (sub : CoefficientSpace 5 → ↥J → Prop) (j : ↥J) (e : ℕ),
          coefficientMeasure 5 (rqPart A q ℓ g S sub j e) ≤
            ENNReal.ofReal ((P * (1+Real.log P+Real.log (d.val 0)⁻¹))^s *
              ((2:ℝ)^e)^(-(73:ℝ))) ∧
          coefficientMeasure 5 (affineCoefficientMap 5
            (coarseIndexCenter L θ hL γ ⟨d,j.val⟩)
            (coarseIndexFrame L θ hL ⟨d,j.val⟩).val '' phasePart A q ℓ g S sub j e) ≤
            ENNReal.ofReal (P^(s+3*chi 5) * ((2:ℝ)^e)^(-(73:ℝ)) *
              (1+Real.log P+Real.log (d.val 0)⁻¹)^(s+3*chi 5))) ∧
        (∀ j : ↥J, ∀ H : ℝ, 1 ≤ H →
          let C := max s ((a+1)*dimension 5)+1+3*chi 5
          coefficientMeasure 5 (affineCoefficientMap 5
            (coarseIndexCenter L θ hL γ ⟨d,j.val⟩)
            (coarseIndexFrame L θ hL ⟨d,j.val⟩).val ''
            RChart.receivedAt A q ℓ g S (fun Y w => sel Y ⟨d,w.val⟩) j H) ≤
            ENNReal.ofReal (P^C * H^(-(73:ℝ)) * (1+Real.log P+Real.log (d.val 0)⁻¹)^C)) ∧
        let Z := fun (Y : CoefficientSpace 5) i => FollowLabel.diagonalState (ℓ i) Y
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


theorem quintic_residual_tail
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (m r a : ℕ) (τ β : ℝ) (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a) :
    ResidualCatalogue hQE m r a ha τ β := by
  have hcat := ordinary_catalogue PaperII.RChart.exact_table (fun _ _ _ _ _ => ∅) hCAD hCell hQE m r a τ β hm hr ha
    (fun T b v e => central_long PaperII.RChart.exact_table hQE T r a b v e hr ha)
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
  refine ⟨F,A,q,g,B,hR,hcnt,hdata,hpack,?_,?_,hrest⟩
  · intro sub j e
    have he := hvol sub j e
    dsimp only at he
    rw [MeasureTheory.measure_empty,add_zero] at he
    obtain ⟨_,_,hd⟩ := coarseDyadicShapes_admissible L hL d.val d.property
    exact ⟨he,PaperII.RChart.original_frame (s := s) (H := (2:ℝ)^e) hP (hd 0).1 (hd 0).2.2
      (by positivity) (hdata j) (phasePart A q ℓ g S sub j e) he⟩
  · intro j H hH
    obtain ⟨_,_,hd⟩ := coarseDyadicShapes_admissible L hL d.val d.property
    refine PaperII.RChart.original_tail A q ℓ g S (fun Y w => sel Y ⟨d,w.val⟩)
      j (s:=s) hP (hd 0).1 (hd 0).2.2 hH (hdata j) ?_
    intro n
    have ht := hvol (fun Y w => sel Y ⟨d,w.val⟩) j n
    dsimp only at ht
    rw [MeasureTheory.measure_empty,add_zero] at ht
    exact ht

#print axioms quintic_residual_tail
end PaperII.RYChart.Swap


