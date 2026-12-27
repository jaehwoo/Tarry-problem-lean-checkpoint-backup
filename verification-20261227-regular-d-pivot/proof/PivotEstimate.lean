import PivotWindow
import PivotRank
import PivotTail
import PivotUnit

/-! II785–799. Every fixed RQ presentation satisfying the catalogue data
is allowed. The exact pivot mask includes the overlap with full rank.
Unique reception, unit volume, dyadic volumes and arbitrary weights use
one allocation. No fifth or sixth test is added to the mask. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open scoped Classical ENNReal
namespace PaperII.DChart.Pivot

def PivotRule (T : Parameters 4) (m r a b v l E s : ℕ) (τ β : ℝ)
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
        a ≤ T.rank ∧ Result T (mixedAgenda 4) r (m-1) a b v 24 τ β P ε F A ∧
        (∀ j, IncFrame.Data (ℓ (q j)) (c j) (B j) (g j) (H j)) ∧
        BinPacking q g Finset.univ Λ 24 ∧
        BinCounts (ρ := RQBins.Bin ε) A P (d.val 0) 24 T.piecePower l ∧
        (∀ Y i j, assigned A q ℓ g Y i j → GlobalChart.length i.2 ≤ P^E / d.val 1) ∧
        (∀ Y ∈ S, ∀ j : ↥J, sel Y ⟨d,j.val⟩ →
          AugmentedTranslationStopped P (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)) ∧
          (window P a (ℓ (q j)) (g j) Y → ∃! i, assigned A q ℓ g Y i j)) ∧
        (∀ j, coefficientMeasure 4 (FollowLabel.representative (ℓ (q j)) (g j) ''
          FollowLabel.phases A q ℓ g j none) ≤ ENNReal.ofReal (P^((a+1)*dimension 4))) ∧
        (∀ (sub : CoefficientSpace 4 → ↥J → Prop) (j : ↥J),
          (∀ Y ∈ S, sub Y j → window P a (ℓ (q j)) (g j) Y) →
          ∀ e : ℕ, coefficientMeasure 4 (rqPart A q ℓ g S sub j e) ≤
            ENNReal.ofReal ((budget P (d.val 0))^s * ((2:ℝ)^e)^(-(36:ℝ)))) ∧
        ∀ Y j, e Y j ↔ sel Y ⟨d,j.val⟩ ∧
          window P a (ℓ (q j)) (g j) Y

theorem fixed_shape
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
      let J := fineAffineCatalogue L 1 θ d.val hL N γ hγ X hX
      let ε := RQBins.scaled (d.val 0) 2
      let ℓ := RQBins.bigScale (δ:=d.val 0) (l:=2)
      let c := fun j : ↥J => coarseIndexCenter L θ hL γ ⟨d,j.val⟩
      let B := fun j : ↥J => (coarseIndexFrame L θ hL ⟨d,j.val⟩).val
      ∀ (q : ↥J → RQBins.Bin ε) (g : ↥J → Gp) (H : ↥J → Matrix (Fin 3) (Fin 3) ℝ),
        (∀ j, IncFrame.Data (ℓ (q j)) (c j) (B j) (g j) (H j)) →
        BinPacking q g Finset.univ Λ 24 →
        (∀ Y ∈ S, ∀ j : ↥J, sel Y ⟨d,j.val⟩ →
          AugmentedTranslationStopped P
            (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j))) →
        let e := fun Y (j : ↥J) => sel Y ⟨d,j.val⟩ ∧ window P a (ℓ (q j)) (g j) Y
        PivotRule T m r a b v l E s τ β d N γ hγ X hX S sel P Λ e ∧
        ∀ sub : CoefficientSpace 4 → ↥J → Prop, (∀ Y ∈ S, ∀ j, sub Y j → e Y j) →
          Dominated (vol B) sub S p (price C u w p P Λ (d.val 0) (d.val 1)
            (middleLoss 4 ((1+η)*(p-1)))) := by
  obtain ⟨T,l,E,hw,hrank,_,_,_,hcat⟩ :=
    regular_assignment hCAD hCell hQE 4 m r a b v 24 2 τ β (mixedAgenda 4) (by decide) hm hr ha
  obtain ⟨s,hvol⟩ := pivot_tail T hw.le r (m-1) a b v hr hrank τ β
  obtain ⟨t₀,hmo⟩ := branch_majorant p η hp hη hs
  let t := t₀ + T.piecePower + l + E + ((s) + 3*chi 4)
  obtain ⟨C,u,w,hC,hu⟩ := hmo t (by unfold t; omega)
  have h1 := (physical_powers 4 p η hp hη hs).1
  refine ⟨T,C,rqA u p,rqB w p,l,E,s,hC,?_⟩
  intro L θ hL d N γ hγ X hX S sel P Λ hP hΛ hθ hθ' J ε ℓ c B q g H hf hpack hstop e
  have hd := (coarseDyadicShapes_admissible L hL d.val d.property).2.2
  have hPQ := budget_ge hP (hd 0).1 (hd 0).2.2
  have hQ := hP.trans hPQ
  obtain ⟨F,A,hr',hcount,hcut₀,hcov₀⟩ := hcat P (d.val 0) hP (hd 0).1 (hd 0).2.2
  have hcut : ∀ Y i j, assigned A q ℓ g Y i j → GlobalChart.length i.2 ≤ P^E / d.val 1 :=
    fun Y i j hi => hcut₀ (hf j) hθ hθ' Y i.2 hi.2
  have hcov (Y : CoefficientSpace 4) (hY : Y ∈ S) (j : ↥J) (hj : e Y j) :
      ∃! i, assigned A q ℓ g Y i j :=
    hcov₀ q g Y j (hstop Y hY j hj.1) (le_trans hj.2 (pivot_fifth _ 3))
  refine ⟨⟨F,A,q,g,H,hrank,hr',hf,hpack,hcount,hcut,?_,?_,?_,fun _ _ => Iff.rfl⟩,?_⟩
  · exact fun Y hY j hj => ⟨hstop Y hY j hj,fun hpiv => hcov Y hY j ⟨hj,hpiv⟩⟩
  · exact unit_volume hP A q ℓ g
  · exact fun sub j => hvol q ℓ g S sub j hP hPQ hr'
  intro sub hsub
  have hv (j : ↥J) : 0 ≤ vol B j := abs_nonneg _
  refine dom_mono hv (rq_cost u w h1 hC.le hP hΛ (hd 0).1 (hd 0).2.2 (hd 1).1 q) ?_
  have hn : 0 ≤ 1 + Real.log P + Real.log (d.val 0)⁻¹ :=
    zero_le_one.trans (lg_one hP (hd 0).1 (hd 0).2.2)
  have hd₂ := (hd 1).1
  have h0 : 0 < P := by linarith
  refine join_bins h1 (by unfold price; positivity) q _ hv sub ?_
  intro i _
  have hb' (j) : (B j).det ≠ 0 := (coarseIndexFrame L θ hL ⟨d,j.val⟩).property.ne'
  refine hu P Λ _ _ hP hΛ (hd 0).1 (hd 0).2.2 (hd 1).1 (hd 1).2.2
    c B H (fun j => ℓ (q j)) g _ S hb' hf ?_ ?_
  · exact fun Y hY j hj => hstop Y hY j (hsub Y hY j hj.2).1
  · refine regular_ordinary A q ℓ g hP hΛ (hd 0).1 (hd 0).2.2 (hd 1).1
      hcount hpack (by unfold t; omega) (by unfold t; omega)
      (b:=E) (by unfold t; omega) hcut ?_ ?_
    · exact fun Y hY j hj => (hcov Y hY j (hsub Y hY j hj.2)).exists
    · refine assigned_tails (s:=s) A q ℓ g S _ hf hQ (by unfold t; omega) ?_
      intro j n _
      exact hvol q ℓ g S _ j hP hPQ hr' (fun Y hY hj => (hsub Y hY j hj.2).2) n

#print axioms fixed_shape
end PaperII.DChart.Pivot
