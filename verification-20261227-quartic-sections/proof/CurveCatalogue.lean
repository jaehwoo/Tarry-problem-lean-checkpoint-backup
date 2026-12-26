import CurveActual
import IncPhysPrepData

/-! The labels of the fine affine catalogue retain their original indices.
The assignment and its middle-side bound are uniform in the coefficient
variable. Coverage below is for the regular branch of the selected set. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
namespace PaperII.CurveSection

theorem catalogue_assignment
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (k m r a b v : ℕ) (t β : ℝ) (Z : Agenda k)
    (hk : 2 ≤ k) (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a) :
    ∃ T : Parameters k, ∃ c E : ℕ, 0 < T.width ∧ a ≤ T.rank ∧ T.rank ≤ T.grid ∧
      0 ≤ T.volumePower ∧ 0 ≤ T.pooledPower ∧
      ∀ {L θ : ℝ} {hL : 0 < L} (d : CoarseShapeIndex L hL)
        (N : FineShapeIndex L 1 θ d.val → Finset ↥rotationGroup3)
        (γ : ℝ) (hγ : 0 < γ) (X : Set PhysicalSpace) (hX : Bornology.IsBounded X)
        (S : Set (CoefficientSpace k)) (sel : CoefficientSpace k → CoarseAffineIndex L θ hL → Prop)
        (P Λ : ℝ), 2 ≤ P → 0 < θ → θ ≤ 1 →
      Incidence.PreparedAt d N γ hγ X hX S sel P Λ →
      let J := fineAffineCatalogue L 1 θ d.val hL N γ hγ X hX
      let ε := RQBins.scaled (d.val 0) 2
      let ℓ := RQBins.bigScale (δ:=d.val 0) (l:=2)
      ∃ (F : Charts T r a P ε) (A : Universal F (P^a))
        (q : ↥J → RQBins.Bin ε) (g : ↥J → Gp) (B : ↥J → Matrix (Fin 3) (Fin 3) ℝ),
        Result T Z r (m-1) a b v 24 t β P ε F A ∧
        BinCounts (ρ := RQBins.Bin ε) A P (d.val 0) 24 T.piecePower c ∧
        (∀ j, IncFrame.Data (ℓ (q j)) (coarseIndexCenter L θ hL γ ⟨d,j.val⟩)
          (coarseIndexFrame L θ hL ⟨d,j.val⟩).val (g j) (B j)) ∧
        BinPacking q g Finset.univ Λ 24 ∧
        let Y := fun (Q : CoefficientSpace k) i => FollowLabel.diagonalState (ℓ i) Q
        let x := fun Q j => input (Y Q (q j)) (g j)
        (∀ Q i j, receiveBin A q (x Q) i j → GlobalChart.length i.2 ≤ P^E / d.val 1) ∧
        ∀ Q ∈ S, ∀ j : ↥J, sel Q ⟨d,j.val⟩ →
          AugmentedTranslationStopped P (augmentedPullback (Y Q (q j)) (g j)) ∧
          ((P^a)⁻¹ ≤ augmentedOrbitSingularValues k (augmentedPullback (Y Q (q j)) (g j)) 4 →
            ∃! i, receiveBin A q (x Q) i j) := by
  obtain ⟨T,c,E,hw,h1,h2,h3,h4,hh⟩ :=
    regular_assignment hCAD hCell hQE k m r a b v 24 2 t β Z hk hm hr ha
  refine ⟨T,c,E,hw,h1,h2,h3,h4,?_⟩
  intro L θ hL d N γ hγ X hX S sel P Λ hP hθ hθ1 hprep
  have hd := (coarseDyadicShapes_admissible L hL d.val d.property).2.2 0
  obtain ⟨q,g,B,hf,hpack,hstop⟩ := hprep
  obtain ⟨F,A,hresult,hcounts,hcut,hcover⟩ := hh P (d.val 0) hP hd.1 hd.2.2
  refine ⟨F,A,q,g,B,hresult,hcounts,hf,hpack,?_⟩
  dsimp only
  constructor
  · intro Q i j h
    exact hcut (hf j) hθ hθ1 Q i.2 h.2
  · intro Q hQ j hj
    have hs := hstop Q hQ j hj
    exact ⟨hs,hcover q g Q j hs⟩

#print axioms catalogue_assignment
end PaperII.CurveSection
