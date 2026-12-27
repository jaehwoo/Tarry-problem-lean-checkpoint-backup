import RQTEvent
import ARankCatalogue

/-! II1161–1169. Use the fixed normal rank in the common
preparation. Original labels retain their multiplicity in the counts. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperI.ChartSelection
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic PaperII.VChart
open scoped Classical
open PaperII.RFChart (envelope envelope_of_result residualBin original_grouping residual_count residual_scale)
namespace PaperII.RAChart

theorem agenda_catalogue (W : Agenda 5)
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (m r a b v : ℕ) (τ β : ℝ) (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a) :
    ∃ T : Parameters 5, ∃ c E : ℕ, T.rank = ChartSelection.normalRank hQE 5 a ha ∧
      0 < T.width ∧ a ≤ T.rank ∧ T.rank ≤ T.grid ∧
      0 ≤ T.volumePower ∧ 0 ≤ T.pooledPower ∧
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
        Result T W r (m-1) a b v 24 τ β P ε F A ∧
        BinCounts (ρ := RQBins.Bin ε) A P (d.val 0) 24 T.piecePower c ∧
        (∀ j, IncFrame.Data (ℓ (q j)) (coarseIndexCenter L θ hL γ ⟨d,j.val⟩)
          (coarseIndexFrame L θ hL ⟨d,j.val⟩).val (g j) (B j)) ∧
        BinPacking q g Finset.univ Λ 24 ∧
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
            ∑ j ∈ I Y, W j = ∑ l ∈ D, ∑ j ∈ (I Y).filter (residualBin A q (x Y) l), W j := by
  obtain ⟨T,c,E,hfix,hw,h1,h2,h3,h4,hcat⟩ :=
    catalogue_assignment_fixed hCAD hCell hQE 5 m r a b v τ β W (by decide) hm hr ha
  refine ⟨T,c,E,hfix,hw,h1,h2,h3,h4,?_⟩
  intro L θ hL d N γ hγ X hX S sel P Λ hP hΛ hθ hθ1 hprep J ε ℓ
  obtain ⟨F,A,q,g,B,hres,hcnt,hf,hpack,hcut,hcov⟩ :=
    hcat d N γ hγ X hX S sel P Λ hP hθ hθ1 hprep
  refine ⟨F,A,q,g,B,hres,hcnt,hf,hpack,?_⟩
  intro Z x R I
  have he (Y) (hY : Y ∈ S) (j : ↥J) (hj : sel Y ⟨d,j.val⟩) :
      R Y j ↔ ∃! l, residualBin A q (x Y) l j := by
    have heq : current (x Y j) = augmentedPullback (Z Y (q j)) (g j) := by
      simp only [x,current,input,state,LinearEquiv.symm_apply_apply]
    unfold R
    rw [← heq]
    exact envelope_of_result hres q (x Y) j (by rw [heq]; exact (hcov Y hY j hj).2)
  refine ⟨?_,fun Y hY j hj => ⟨(hcov Y hY j hj).1,he Y hY j hj⟩,?_,?_,?_⟩
  · intro Y l j hj
    refine ⟨?_,hcut Y l j hj⟩
    unfold GlobalChart.length
    cases level l.2 with
    | none => exact le_rfl
    | some e => exact one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  · intro Y l
    exact residual_count hcnt q (Z Y) g Finset.univ hΛ hpack (I Y) (Finset.subset_univ _) l
  · exact residual_scale hcnt q x (fun Y j => j ∈ I Y)
  · intro Y hY
    apply original_grouping (I Y) (residualBin A q (x Y))
    intro j hj
    obtain ⟨_,hs,hrj⟩ := Finset.mem_filter.mp hj
    exact (he Y hY j hs).mp hrj

#print axioms agenda_catalogue
end PaperII.RAChart

