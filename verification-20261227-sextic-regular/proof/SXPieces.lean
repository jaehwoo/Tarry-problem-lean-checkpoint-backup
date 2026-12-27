import SXVAnchor
import SXHeight

/-! II1285–1298. Fibers of each receiving label are Borel.
For every original label the two estimates use the same physical frame.
The event records length itself, including both sources of length one. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open PaperII.SRChart (receivedAt original_tail)
open scoped Classical ENNReal
namespace PaperII.SVChart

theorem input_borel (ℓ : Fin 3 → ℝ) (z : Gp) :
    Measurable (fun Y : CoefficientSpace 6 => input (FollowLabel.diagonalState ℓ Y) z) := by
  have hc : Continuous (fun Y : CoefficientSpace 6 =>
      augmentedStateCoordinates 6 (FollowLabel.diagonalState ℓ Y)) := by
    refine continuous_pi ?_
    rintro (i|i|i)
    · exact (continuous_apply i).comp
        (affineCoefficientMap 6 0 (Matrix.diagonal ℓ)).continuous_of_finiteDimensional
    · exact (continuous_const : Continuous (fun _ : CoefficientSpace 6 => (0:ℝ)))
    · exact (continuous_const : Continuous (fun _ : CoefficientSpace 6 => Matrix.diagonal ℓ i.1 i.2))
  exact hc.measurable.prodMk measurable_const

theorem assigned_implies_mode {κ ρ : Type} {r N : ℕ} {K M W D : ℝ}
    {F : ∀ z : Five 6, Family z K M r N W}
    {A : Universal F D} {q : κ → ρ} {ℓ : ρ → Fin 3 → ℝ} {g : κ → Gp}
    {Y : CoefficientSpace 6} {i : ρ × Piece F} {j : κ}
    (h : assigned A q ℓ g Y i j) : regularBranch A (ℓ (q j)) (g j) Y := by
  obtain ⟨u,b,l⟩ := i
  exact ⟨b,A.valid_mode b l _ h.2⟩

def fixedPower (a s : ℕ) := max s ((a+1)*dimension 6)+1+3*chi 6

def PreparedRegular (m r a b v : ℕ) (τ β : ℝ) : Prop :=
  ∃ T : Parameters 6, ∃ l E s t : ℕ,
      ∀ {L θ : ℝ} {hL : 0 < L} (d : CoarseShapeIndex L hL)
        (N : FineShapeIndex L 1 θ d.val → Finset ↥rotationGroup3)
        (γ : ℝ) (hγ : 0 < γ) (X : Set PhysicalSpace) (hX : Bornology.IsBounded X)
        (S : Set (CoefficientSpace 6)) (sel : CoefficientSpace 6 → CoarseAffineIndex L θ hL → Prop)
        (P Λ : ℝ), 2 ≤ P → 0 ≤ Λ → 0 < θ → θ ≤ 1 →
      Incidence.PreparedAt d N γ hγ X hX S sel P Λ →
      let J := fineAffineCatalogue L 1 θ d.val hL N γ hγ X hX
      let ε := RQBins.scaled (d.val 0) 2
      let ℓ := RQBins.bigScale (δ:=d.val 0) (l:=2)
      let c := fun j : ↥J => coarseIndexCenter L θ hL γ ⟨d,j.val⟩
      let B := fun j : ↥J => (coarseIndexFrame L θ hL ⟨d,j.val⟩).val
      ∃ (F : Charts T r a P ε) (A : Universal F (P^a))
        (q : ↥J → RQBins.Bin ε) (g : ↥J → Gp) (H : ↥J → Matrix (Fin 3) (Fin 3) ℝ),
        Result T (PaperII.SYChart.Swap.jointAgenda 6) r (m-1) a b v 24 τ β P ε F A ∧
        (∀ j, IncFrame.Data (ℓ (q j)) (c j) (B j) (g j) (H j)) ∧
        BinPacking q g Finset.univ Λ 24 ∧
        BinCounts (ρ := RQBins.Bin ε) A P (d.val 0) 24 T.piecePower l ∧
        (∀ Y i j, assigned A q ℓ g Y i j → GlobalChart.length i.2 ≤ P^E / d.val 1) ∧
        (∀ Y ∈ S, ∀ j : ↥J, sel Y ⟨d,j.val⟩ →
          AugmentedTranslationStopped P (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)) ∧
          ((P^a)⁻¹ ≤ augmentedOrbitSingularValues 6
            (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)) 4 →
            ∃! i, assigned A q ℓ g Y i j)) ∧
        (∀ j i, MeasurableSet {Y | assigned A q ℓ g Y i j}) ∧
        (∀ Y i, ((Finset.univ.filter (assigned A q ℓ g Y i)).card : ℝ) ≤
          P^T.piecePower * Λ * GlobalChart.length i.2) ∧
        (∀ Y ∈ S, ∀ j : ↥J, sel Y ⟨d,j.val⟩ →
          ((P^a)⁻¹ ≤ augmentedOrbitSingularValues 6
            (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)) 4 ↔
            ∃! i, assigned A q ℓ g Y i j)) ∧
        ∀ (j : ↥J) (R : ℝ), 1 ≤ R →
          let sel₀ := fun Y (w : ↥J) => sel Y ⟨d,w.val⟩
          let good := fun Y w => sel₀ Y w ∧ dBranch A (ℓ (q w)) (g w) Y
          let phase := affineCoefficientMap 6 (c j) (B j)
          let lg₁ := 1+Real.log P+Real.log (d.val 0)⁻¹
          coefficientMeasure 6 (phase '' receivedAt A q ℓ g S sel₀ j R) ≤
            ENNReal.ofReal (P^(fixedPower a s)*R^(-(148:ℝ))*lg₁^(fixedPower a s)) ∧
          coefficientMeasure 6 (phase '' receivedAt A q ℓ g S good j R) ≤
            ENNReal.ofReal (P^(fixedPower a t)*R^(-(164:ℝ))*lg₁^(fixedPower a t))

theorem prepared_regular {m r a b v : ℕ} {τ β : ℝ}
    (tail : AnchorEstimate m r a b v τ β) : PreparedRegular m r a b v τ β := by
  obtain ⟨T,l,E,s,t,hcat⟩ := tail
  refine ⟨T,l,E,s,t,?_⟩
  intro L θ hL d N γ hγ X hX S sel P Λ hP hΛ hθ hθ' hsel J ε ℓ c B
  obtain ⟨F,A,q,g,H,hR,hf,hpack,hcnt,hcut,hcov,hvol,hgood⟩ :=
    hcat d N γ hγ X hX S sel P Λ hP hΛ hθ hθ' hsel
  refine ⟨F,A,q,g,H,hR,hf,hpack,hcnt,hcut,hcov,?_,?_,?_,?_⟩
  · intro j i
    exact hcnt.measurable q
      (fun Y w => input (FollowLabel.diagonalState (ℓ (q w)) Y) (g w)) j
      (input_borel _ _) i
  · intro Y i
    exact hcnt.count q (fun x => FollowLabel.diagonalState (ℓ x) Y) g
      Finset.univ Λ hΛ hpack i
  · intro Y hY j hj
    refine ⟨(hcov Y hY j hj).2,?_⟩
    rintro ⟨i,hi,_⟩
    obtain ⟨z,hz⟩ := assigned_implies_mode hi
    have ht := (A.legal _ _ hz).1.2.2
    simpa only [input,current,state,LinearEquiv.symm_apply_apply] using ht
  · intro j R hR' sel₀ good phase lg₁
    obtain ⟨_,_,hw⟩ := coarseDyadicShapes_admissible L hL d.val d.property
    exact ⟨original_tail A q ℓ g S sel₀ j (s:=s) (decay:=148) hP (hw 0).1 (hw 0).2.2
      hR' (hf j) (hvol sel₀ j), original_tail A q ℓ g S good j (s:=t) (decay:=164)
      hP (hw 0).1 (hw 0).2.2 hR' (hf j) (hgood good j (fun _ _ h => h.2))⟩

#print axioms input_borel
#print axioms assigned_implies_mode
#print axioms prepared_regular
end PaperII.SVChart
