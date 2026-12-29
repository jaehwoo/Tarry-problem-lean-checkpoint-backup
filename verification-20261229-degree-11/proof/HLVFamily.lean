import HLPieces
import HLVLevels
import HLVAnchor
import HLVShape

/-! II1592–1632. On the actual prepared catalogue, any selected
subcollection belonging to the regular region in a fixed RQ bin
obeys the degree-11 incidence estimate. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection
open PaperII.Quartic (budget budget_ge lg lg_one double_cost)
open scoped Classical ENNReal
namespace PaperII.LVChart

theorem allocated_majorant (m r a b v : ℕ) (τ β : ℝ)
    (tail : AnchorEstimate m r a b v τ β)
    (p η : ℝ) (hp : (chi 11 : ℝ)+3 < p) (hη : 0 < η)
    (hs : (1+η)*(p-1) < 1139) :
    ∃ T : Parameters 11, ∃ C : ℝ, ∃ u w l E s : ℕ, 0 < C ∧
      ∀ {L θ : ℝ} {hL : 0 < L} (d : CoarseShapeIndex L hL)
        (N : FineShapeIndex L 1 θ d.val → Finset ↥rotationGroup3)
        (γ : ℝ) (hγ : 0 < γ) (X : Set PhysicalSpace) (hX : Bornology.IsBounded X)
        (S : Set (CoefficientSpace 11)) (sel : CoefficientSpace 11 → CoarseAffineIndex L θ hL → Prop)
        (P Λ : ℝ), 2 ≤ P → 0 ≤ Λ → 0 < θ → θ ≤ 1 →
      Incidence.PreparedAt d N γ hγ X hX S sel P Λ →
      let J := fineAffineCatalogue L 1 θ d.val hL N γ hγ X hX
      let ε := RQBins.scaled (d.val 0) 2
      let ℓ := RQBins.bigScale (δ:=d.val 0) (l:=2)
      let c := fun j : ↥J => coarseIndexCenter L θ hL γ ⟨d,j.val⟩
      let B := fun j : ↥J => (coarseIndexFrame L θ hL ⟨d,j.val⟩).val
      ∃ (F : Charts T r a P ε) (A : Universal F (P^a))
        (q : ↥J → RQBins.Bin ε) (g : ↥J → Gp) (H : ↥J → Matrix (Fin 3) (Fin 3) ℝ),
        Result T (PaperII.LYChart.Swap.jointAgenda 11) r (m-1) a b v 24 τ β P ε F A ∧
        (∀ j, IncFrame.Data (ℓ (q j)) (c j) (B j) (g j) (H j)) ∧
        BinPacking q g Finset.univ Λ 24 ∧
        BinCounts (ρ := RQBins.Bin ε) A P (d.val 0) 24 T.piecePower l ∧
        (∀ Y i j, assigned A q ℓ g Y i j → GlobalChart.length i.2 ≤ P^E / d.val 1) ∧
        (∀ Y ∈ S, ∀ j : ↥J, sel Y ⟨d,j.val⟩ →
          AugmentedTranslationStopped P (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)) ∧
          ((P^a)⁻¹ ≤ augmentedOrbitSingularValues 11
            (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)) 4 →
            ∃! i, assigned A q ℓ g Y i j)) ∧
        (∀ (sub : CoefficientSpace 11 → ↥J → Prop) (j : ↥J),
          ∀ e : ℕ, coefficientMeasure 11 (rqPart A q ℓ g S sub j e) ≤
            ENNReal.ofReal ((budget P (d.val 0))^s * ((2:ℝ)^e)^(-(1139:ℝ)))) ∧
        ∀ i : RQBins.Bin ε,
        let high := fun Y j => (P^a)⁻¹ ≤ augmentedOrbitSingularValues 11
          (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)) 4
        ∀ sub : CoefficientSpace 11 → ↥J → Prop,
          (∀ Y ∈ S, ∀ j, sub Y j → q j = i ∧ sel Y ⟨d,j.val⟩ ∧ high Y j ∧
            regularBranch A (ℓ (q j)) (g j) Y) →
        Dominated (vol B) sub S p
          (price C u w p P Λ (d.val 0) (d.val 1) (middleLoss 11 ((1+η)*(p-1)))) := by
  obtain ⟨T,l,E,s,_,hcat⟩ := tail
  obtain ⟨t₀,hmo⟩ := branch_majorant p η hp hη hs
  let t := t₀ + T.piecePower + l + E + ((s) + 3*chi 11)
  obtain ⟨C,u,w,hC,hu⟩ := hmo t (by unfold t; omega)
  refine ⟨T,C,u,w,l,E,s,hC,?_⟩
  intro L θ hL d N γ hγ X hX S sel P Λ hP hΛ hθ hθ' hprep J ε ℓ c B
  have hd := (coarseDyadicShapes_admissible L hL d.val d.property).2.2
  have hPQ := budget_ge hP (hd 0).1 (hd 0).2.2
  have hQ := hP.trans hPQ
  obtain ⟨F,A,q,g,H,hr',hf,hpack,hcount,hcut,hcov,hvol,_⟩ :=
    hcat d N γ hγ X hX S sel P Λ hP hΛ hθ hθ' hprep
  refine ⟨F,A,q,g,H,hr',hf,hpack,hcount,hcut,hcov,hvol,?_⟩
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
      exact hvol sub j n

#print axioms allocated_majorant
end PaperII.LVChart
end

/-! II1592–1632. The predicate on the original fine labels is fixed by the
same preparation that supplies the counts and the coefficient volumes. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection
open PaperII.Quartic (budget budget_ge lg lg_one double_cost)
open scoped Classical ENNReal
namespace PaperII.LVChart

open PaperII.LRChart (receivedAt original_tail)

def Realizes (T : Parameters 11) (m r a b v l E s : ℕ) (τ β : ℝ)
      {L θ : ℝ} {hL : 0 < L} (d : CoarseShapeIndex L hL)
        (N : FineShapeIndex L 1 θ d.val → Finset ↥rotationGroup3)
        (γ : ℝ) (hγ : 0 < γ) (X : Set PhysicalSpace) (hX : Bornology.IsBounded X)
        (S : Set (CoefficientSpace 11)) (sel : CoefficientSpace 11 → CoarseAffineIndex L θ hL → Prop)
        (P Λ : ℝ)
        (e : CoefficientSpace 11 → ↥(fineAffineCatalogue L 1 θ d.val hL N γ hγ X hX) → Prop) : Prop :=
      let J := fineAffineCatalogue L 1 θ d.val hL N γ hγ X hX
      let ε := RQBins.scaled (d.val 0) 2
      let ℓ := RQBins.bigScale (δ:=d.val 0) (l:=2)
      let c := fun j : ↥J => coarseIndexCenter L θ hL γ ⟨d,j.val⟩
      let B := fun j : ↥J => (coarseIndexFrame L θ hL ⟨d,j.val⟩).val
      ∃ (F : Charts T r a P ε) (A : Universal F (P^a))
        (q : ↥J → RQBins.Bin ε) (g : ↥J → Gp) (H : ↥J → Matrix (Fin 3) (Fin 3) ℝ),
        Result T (PaperII.LYChart.Swap.jointAgenda 11) r (m-1) a b v 24 τ β P ε F A ∧
        (∀ j, IncFrame.Data (ℓ (q j)) (c j) (B j) (g j) (H j)) ∧
        BinPacking q g Finset.univ Λ 24 ∧
        BinCounts (ρ := RQBins.Bin ε) A P (d.val 0) 24 T.piecePower l ∧
        (∀ Y i j, assigned A q ℓ g Y i j → GlobalChart.length i.2 ≤ P^E / d.val 1) ∧
        (∀ Y ∈ S, ∀ j : ↥J, sel Y ⟨d,j.val⟩ →
          AugmentedTranslationStopped P (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)) ∧
          ((P^a)⁻¹ ≤ augmentedOrbitSingularValues 11
            (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)) 4 →
            ∃! i, assigned A q ℓ g Y i j)) ∧
        (∀ j i, MeasurableSet {Y | assigned A q ℓ g Y i j}) ∧
        (∀ Y i, ((Finset.univ.filter (assigned A q ℓ g Y i)).card : ℝ) ≤
          P^T.piecePower * Λ * GlobalChart.length i.2) ∧
        (∀ Y ∈ S, ∀ j : ↥J, sel Y ⟨d,j.val⟩ →
          ((P^a)⁻¹ ≤ augmentedOrbitSingularValues 11
            (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)) 4 ↔
            ∃! i, assigned A q ℓ g Y i j)) ∧
        (∀ (sub : CoefficientSpace 11 → ↥J → Prop) (j : ↥J) (R : ℝ), 1 ≤ R →
          coefficientMeasure 11 (affineCoefficientMap 11 (c j) (B j) ''
            receivedAt A q ℓ g S sub j R) ≤ ENNReal.ofReal
            (P^(fixedPower a s)*R^(-(1139:ℝ))*(1+Real.log P+Real.log (d.val 0)⁻¹)^(fixedPower a s))) ∧
        (∀ (sub : CoefficientSpace 11 → ↥J → Prop) (j : ↥J),
          ∀ n : ℕ, let H := (2:ℝ)^n
                   let V := ENNReal.ofReal (P^(2*s)*(1+Real.log (d.val 0)⁻¹)^s*H^(-(1139:ℝ)))
                   coefficientMeasure 11 (rqPart A q ℓ g S sub j n) ≤ V ∧
                   coefficientMeasure 11 (affineCoefficientMap 11 (c j) (B j) ''
                     phasePart A q ℓ g S sub j n) ≤ ENNReal.ofReal ((8:ℝ)^1001)*V) ∧
        (∀ Y ∈ S, ∀ j, e Y j ↔ sel Y ⟨d,j.val⟩ ∧
          (P^a)⁻¹ ≤ augmentedOrbitSingularValues 11
            (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)) 4) ∧
        ∀ Y j, e Y j ↔ sel Y ⟨d,j.val⟩ ∧
          (P^a)⁻¹ ≤ augmentedOrbitSingularValues 11
            (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)) 4 ∧
          regularBranch A (ℓ (q j)) (g j) Y

theorem all_bins (m r a b v : ℕ) (τ β : ℝ)
    (tail : AnchorEstimate m r a b v τ β)
    (p η : ℝ) (hp : (chi 11 : ℝ)+3 < p) (hη : 0 < η)
    (hs : (1+η)*(p-1) < 1139) :
    ∃ T : Parameters 11, ∃ C : ℝ, ∃ u w l E s : ℕ, 0 < C ∧
      ∀ {L θ : ℝ} {hL : 0 < L} (d : CoarseShapeIndex L hL)
        (N : FineShapeIndex L 1 θ d.val → Finset ↥rotationGroup3)
        (γ : ℝ) (hγ : 0 < γ) (X : Set PhysicalSpace) (hX : Bornology.IsBounded X)
        (S : Set (CoefficientSpace 11)) (sel : CoefficientSpace 11 → CoarseAffineIndex L θ hL → Prop)
        (P Λ : ℝ), 2 ≤ P → 0 ≤ Λ → 0 < θ → θ ≤ 1 →
      Incidence.PreparedAt d N γ hγ X hX S sel P Λ →
      let J := fineAffineCatalogue L 1 θ d.val hL N γ hγ X hX
      let B := fun j : ↥J => (coarseIndexFrame L θ hL ⟨d,j.val⟩).val
      ∃ e : CoefficientSpace 11 → ↥J → Prop,
        Realizes T m r a b v l E s τ β d N γ hγ X hX S sel P Λ e ∧
        (∀ Y j, e Y j → sel Y ⟨d,j.val⟩) ∧
        ∀ sub : CoefficientSpace 11 → ↥J → Prop, (∀ Y ∈ S, ∀ j, sub Y j → e Y j) →
          Dominated (vol B) sub S p (price C u w p P Λ (d.val 0) (d.val 1)
            (middleLoss 11 ((1+η)*(p-1)))) := by
  obtain ⟨T,C,u,w,l,E,s,hC,H⟩ := allocated_majorant m r a b v τ β tail p η hp hη hs
  have h1 := (degree11_powers p η hp).1
  refine ⟨T,C,rqA u p,rqB w p,l,E,s,hC,?_⟩
  intro L θ hL d N γ hγ X hX S sel P Λ hP hΛ hθ hθ' hprep J B
  obtain ⟨F,A,q,g,G,hres,hf,hpack,hcount,hcut,hcov,hvol,hbin⟩ :=
    H d N γ hγ X hX S sel P Λ hP hΛ hθ hθ' hprep
  let ℓ := RQBins.bigScale (δ:=d.val 0) (l:=2)
  let e := fun Y (j : ↥J) => sel Y ⟨d,j.val⟩ ∧
    (P^a)⁻¹ ≤ augmentedOrbitSingularValues 11
      (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)) 4 ∧
    regularBranch A (ℓ (q j)) (g j) Y
  have hd := (coarseDyadicShapes_admissible L hL d.val d.property).2.2
  refine ⟨e,⟨F,A,q,g,G,hres,hf,hpack,hcount,hcut,hcov,?_,?_,?_,?_,?_,?_,fun _ _ => Iff.rfl⟩,
    fun _ _ h => h.1,?_⟩
  · intro j i
    exact hcount.measurable q
      (fun Y w => input (FollowLabel.diagonalState (ℓ (q w)) Y) (g w)) j
      (input_borel _ _) i
  · intro Y i
    exact hcount.count q (fun x => FollowLabel.diagonalState (ℓ x) Y) g
      Finset.univ Λ hΛ hpack i
  · intro Y hY j hj
    refine ⟨(hcov Y hY j hj).2,?_⟩
    rintro ⟨i,hi,_⟩
    obtain ⟨z,hz⟩ := assigned_implies_mode hi
    have ht := (A.legal _ _ hz).1.2.2
    simpa only [input,current,state,LinearEquiv.symm_apply_apply] using ht
  · intro sub j R hR
    exact original_tail A q ℓ g S sub j (s:=s) (decay:=1139) hP (hd 0).1 (hd 0).2.2
      hR (hf j) (hvol sub j)
  · intro sub j n Hn V
    have hb : coefficientMeasure 11 (rqPart A q ℓ g S sub j n) ≤ V :=
      (hvol sub j n).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (printed_budget s hP (hd 0).1 (hd 0).2.2) (by positivity)))
    refine ⟨hb,?_⟩
    have hrep := DChart.restricted_anchor (hf j) (phasePart A q ℓ g S sub j n)
    rw [show chi 11 = 1001 by decide] at hrep
    exact hrep.trans (mul_le_mul_of_nonneg_left hb (zero_le _))
  · intro Y hY j
    refine ⟨fun h => ⟨h.1,h.2.1⟩,?_⟩
    rintro ⟨hj,hh⟩
    obtain ⟨⟨_,b,l⟩,hl,_⟩ := (hcov Y hY j hj).2 hh
    exact ⟨hj,hh,b,A.valid_mode b l _ hl.2⟩
  intro sub hsub
  have hv (j : ↥J) : 0 ≤ vol B j := abs_nonneg _
  refine DChart.dom_mono hv (rq_cost u w h1 hC.le hP hΛ (hd 0).1 (hd 0).2.2 (hd 1).1 q) ?_
  have hn : 0 ≤ 1 + Real.log P + Real.log (d.val 0)⁻¹ :=
    zero_le_one.trans (lg_one hP (hd 0).1 (hd 0).2.2)
  have hd₂ := (hd 1).1
  have h0 : 0 < P := by linarith
  refine DChart.join_bins h1 (by unfold price; positivity) q _ hv sub ?_
  intro i _
  exact hbin i _ (fun Y hY j h => ⟨h.1,hsub Y hY j h.2⟩)

#print axioms all_bins
end PaperII.LVChart
end

/-! II1592–1632. At each prepared shape the same
assignment supplies the fixed-anchor bound and the integral for
every prescribed nonnegative sequence. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection MeasureTheory
open PaperII.Quartic (budget)
open scoped Classical ENNReal
namespace PaperII.LVChart

def FixedShape (m r a b v : ℕ) (τ β p : ℝ) : Prop :=
    ∃ T : Parameters 11, ∃ C : ℝ, ∃ u w l E s : ℕ, 0 < C ∧
      ∀ {L θ : ℝ} {hL : 0 < L} (d : CoarseShapeIndex L hL)
        (N : FineShapeIndex L 1 θ d.val → Finset ↥rotationGroup3)
        (γ : ℝ) (hγ : 0 < γ) (X : Set PhysicalSpace) (hX : Bornology.IsBounded X)
        (S : Set (CoefficientSpace 11)) (sel : CoefficientSpace 11 → CoarseAffineIndex L θ hL → Prop)
        (P Λ : ℝ), 2 ≤ P → 0 ≤ Λ → 0 < θ → θ ≤ 1 →
      Incidence.PreparedAt d N γ hγ X hX S sel P Λ →
      let J := fineAffineCatalogue L 1 θ d.val hL N γ hγ X hX
      let B := fun j : ↥J => (coarseIndexFrame L θ hL ⟨d,j.val⟩).val
      ∃ e : CoefficientSpace 11 → ↥J → Prop,
        Realizes T m r a b v l E s τ β d N γ hγ X hX S sel P Λ e ∧
        ∀ sub : CoefficientSpace 11 → ↥J → Prop, (∀ Y ∈ S, ∀ j, sub Y j → e Y j) →
          ∀ b : ↥J → ℝ, (∀ j, 0 ≤ b j) →
          (∫⁻ Y in S, (ENNReal.ofReal (∑ j, if sub Y j then b j * |(B j).det| else 0))^p
            ∂coefficientMeasure 11) ≤
          ENNReal.ofReal (C*P^u*Λ^(p-1)*(1+Real.log (d.val 0)⁻¹)^w *
            ∑ j, b j^p * |(B j).det|^(p-1001))

theorem fixed_shape (m r a b v : ℕ) (τ β : ℝ)
    (tail : AnchorEstimate m r a b v τ β)
    (p η : ℝ) (hp : 1004 < p) (hη : 0 < η) (hq : (1+η)*(p-1) < 1139) :
    FixedShape m r a b v τ β p := by
  have hp' : (chi 11 : ℝ)+3 < p := by norm_num [show chi 11 = 1001 by decide]; exact hp
  obtain ⟨T,C,u,w,l,E,s,hC,H⟩ := all_bins m r a b v τ β tail p η hp' hη hq
  refine ⟨T,C,u+w,w,l,E,s,hC,?_⟩
  intro L θ hL d N γ hγ X hX S sel P Λ hP hΛ hθ hθ' hprep J B
  obtain ⟨e,hreal,_,hdom⟩ := H d N γ hγ X hX S sel P Λ hP hΛ hθ hθ' hprep
  have hd := (coarseDyadicShapes_admissible L hL d.val d.property).2.2 0
  refine ⟨e,hreal,?_⟩
  intro sub hsub
  exact printed_bound (B:=B) (d₂:=d.val 1) (u:=u) (w:=w) hC.le hP hΛ hd.1 hd.2.2 (hdom sub hsub)

#print axioms fixed_shape
end PaperII.LVChart
end

/-! II1592–1632. Specialize to the original coarse family, keeping one RQ
allocation per shape. The powers precede the family. Its own δ fixes the
cutoff simultaneously for all amplitudes and all weights. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection
open PaperII.Quartic (budget budget_ge lg lg_one double_cost)
open scoped Classical ENNReal
namespace PaperII.LVChart

variable {p Ap Bp Cnet : ℝ}

abbrev Rule (D : MainAssemblyDecember.Family 11 p Ap Bp Cnet)
    (K : Set PhysicalSpace) (hK : IsCompact K) (R : ℝ) (hR : 2 ≤ R) :=
      let L := D.c_len K hK / R
      let hL : 0 < L := div_pos (D.hc_len K hK) (by linarith)
      let θ := D.θ K hK
      let lam := sourceRegularization 2 2 R
      let hlam := sourceRegularization_pos 2 2 R le_rfl le_rfl hR
      let ρ := D.c0 K hK * Real.sqrt lam
      let γ := 1 * θ * ρ
      let hγ : 0 < γ := mul_pos (mul_pos one_pos (D.hθ K hK))
        (mul_pos (D.hc0 K hK) (Real.sqrt_pos.mpr hlam))
      let N := D.N K hK R hR
      let X := D.X K hK
      let hX := D.hX K hK
      ∀ d : CoarseShapeIndex L hL, CoefficientSpace 11 →
        ↥(fineAffineCatalogue L 1 θ d.val hL (N d) γ hγ X hX) → Prop

def PhysicalAllocation (T : Parameters 11) (m r a b v l E s : ℕ) (τ β η : ℝ)
    (D : MainAssemblyDecember.Family 11 p Ap Bp Cnet)
    (K : Set PhysicalSpace) (hK : IsCompact K)
    (C W B R : ℝ) (hR : 2 ≤ R) (e : Rule D K hK R hR) : Prop :=
      let L := D.c_len K hK / R
      let hL : 0 < L := div_pos (D.hc_len K hK) (by linarith)
      let θ := D.θ K hK
      let lam := sourceRegularization 2 2 R
      let hlam := sourceRegularization_pos 2 2 R le_rfl le_rfl hR
      let ρ := D.c0 K hK * Real.sqrt lam
      let γ := 1 * θ * ρ
      let hγ : 0 < γ := mul_pos (mul_pos one_pos (D.hθ K hK))
        (mul_pos (D.hc0 K hK) (Real.sqrt_pos.mpr hlam))
      let N := D.N K hK R hR
      let X := D.X K hK
      let hX := D.hX K hK
      let sel := fun (Y : CoefficientSpace 11) j =>
        CoarseLowLinearSelected L θ hL N γ hγ X hX ρ 1 lam hlam Y (R^D.δ) j
      ∀ d : CoarseShapeIndex L hL,
        let J := fineAffineCatalogue L 1 θ d.val hL (N d) γ hγ X hX
        let priceR := B*(R^D.δ)^Ap*(sourceLogScale 2 R)^Bp*(d.val 1)^(-middleLoss 11 ((1+η)*(p-1)))
        Realizes T m r a b v l E s τ β d (N d) γ hγ X hX (coefficientAnnulus 11 R)
          sel (C*R^D.δ) (W*(sourceLogScale 2 R)^3) (e d) ∧
        (∀ Y j, e d Y j → sel Y ⟨d,j.val⟩) ∧
        ∀ sub : CoefficientSpace 11 → ↥J → Prop,
          (∀ Y ∈ coefficientAnnulus 11 R, ∀ j, sub Y j → e d Y j) →
          Dominated (fun j => |(coarseIndexFrame L θ hL ⟨d,j.val⟩).val.det|)
            sub (coefficientAnnulus 11 R) p priceR

theorem physical_allocation (m r a b v : ℕ) (τ β : ℝ)
    (tail : AnchorEstimate m r a b v τ β)
    (p η : ℝ) (hp : (chi 11 : ℝ)+3 < p) (hη : 0 < η)
    (hs : (1+η)*(p-1) < 1139) :
    ∃ T : Parameters 11, ∃ l E s : ℕ, ∃ U V : ℝ,
    ∀ {Z : ℝ} (D : MainAssemblyDecember.Family 11 p U V Z)
      (K : Set PhysicalSpace) (hK : IsCompact K),
      ∃ C W B : ℝ, 2 ≤ C ∧ 0 < W ∧ 0 ≤ B ∧
      ∀ R : ℝ, ∀ hR : 2 ≤ R, ∃ e : Rule D K hK R hR,
        PhysicalAllocation T m r a b v l E s τ β η D K hK C W B R hR e := by
  obtain ⟨T,C₀,u,w,l,E,s,h₀,H⟩ := all_bins m r a b v τ β tail p η hp hη hs
  have hp1 := (degree11_powers p η hp).1
  refine ⟨T,l,E,s,((u+w : ℕ):ℝ),3*(p-1)+(w:ℝ),?_⟩
  intro Z D K hK
  obtain ⟨C,W,hC,hW,prep⟩ := source_prepared_at D K hK
  obtain ⟨B,hB,hb⟩ := Incidence.radius_uniform hp1 u w h₀.le hC hW.le
    (D.hc_len K hK) (D.len_le K hK)
  refine ⟨C,W,B,hC,hW,hB,?_⟩
  intro R hR
  have hT : 1 ≤ R^D.δ := Real.one_le_rpow (by linarith) D.hδ.le
  let hrule := fun (d : CoarseShapeIndex (D.c_len K hK / R)
      (div_pos (D.hc_len K hK) (show 0 < R by linarith))) =>
    let pr := prep R hR d _ hT
    H d _ _ _ _ _ _ _ _ _ pr.2.2.2.1 pr.2.2.2.2.1 pr.2.2.2.2.2.1 pr.2.2.2.2.2.2.1 pr.2.2.2.2.2.2.2
  choose e he hsel hdom using hrule
  refine ⟨e,?_⟩
  intro d J priceR
  refine ⟨he d,hsel d,?_⟩
  intro sub hsub
  obtain ⟨hd,hd1,hd₂,_⟩ := prep R hR d _ hT
  exact DChart.dom_mono (fun _ => abs_nonneg _)
    (mul_le_mul_of_nonneg_right (hb hT hR hd hd1) (Real.rpow_nonneg hd₂.le _)) (hdom d sub hsub)

#print axioms physical_allocation
end PaperII.LVChart
end

/-! II1592–1632. At each label the assigned regular predicate is Borel
on the entire coefficient space. Its mode already imposes the fifth
singular-value test through the domain of the universal allocation. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection
open PaperII.Quartic (budget budget_ge lg lg_one double_cost)
open scoped Classical ENNReal
namespace PaperII.LVChart

variable {r N : ℕ} {K M U L : ℝ} {G : ∀ b : Five 11, Family b K M r N U}

theorem branch_high {A : Universal G L} {ℓ : Fin 3 → ℝ} {z : Gp} {Y : CoefficientSpace 11}
    (h : regularBranch A ℓ z Y) :
    L⁻¹ ≤ augmentedOrbitSingularValues 11
      (augmentedPullback (FollowLabel.diagonalState ℓ Y) z) 4 := by
  obtain ⟨b,hb⟩ := h
  have ht := (A.legal _ _ hb).1.2.2
  simpa only [input,current,state,LinearEquiv.symm_apply_apply] using ht

theorem branch_measurable (A : Universal G L) (ℓ : Fin 3 → ℝ) (z : Gp) :
    MeasurableSet {Y | regularBranch A ℓ z Y} := by
  have hc : Continuous (fun Y : CoefficientSpace 11 =>
      augmentedStateCoordinates 11 (FollowLabel.diagonalState ℓ Y)) := by
    refine continuous_pi ?_
    rintro (i|i|i)
    · exact (continuous_apply i).comp
        (affineCoefficientMap 11 0 (Matrix.diagonal ℓ)).continuous_of_finiteDimensional
    · exact (continuous_const : Continuous (fun _ : CoefficientSpace 11 => (0:ℝ)))
    · exact (continuous_const : Continuous (fun _ : CoefficientSpace 11 => Matrix.diagonal ℓ i.1 i.2))
  have hm : Measurable (fun Y : CoefficientSpace 11 => input (FollowLabel.diagonalState ℓ Y) z) :=
    hc.measurable.prodMk measurable_const
  unfold regularBranch
  rw [Set.setOf_exists]
  refine MeasurableSet.iUnion fun b => ?_
  exact (A.meas b).preimage hm

theorem allocation_measurable {p U V Z η : ℝ} {T : Parameters 11} {m r a b v l E s : ℕ}
    {τ β : ℝ} {D : MainAssemblyDecember.Family 11 p U V Z}
    {K : Set PhysicalSpace} {hK : IsCompact K} {C W B R : ℝ} {hR : 2 ≤ R}
    {e : Rule D K hK R hR}
    (he : PhysicalAllocation T m r a b v l E s τ β η D K hK C W B R hR e) :
    ∀ d j, MeasurableSet {Y | e d Y j} := by
  intro d j
  obtain ⟨F,A,q,g,H,_,_,_,_,_,_,_,_,_,_,_,_,heq⟩ := (he d).1
  let ℓ := RQBins.bigScale (δ:=d.val 0) (l:=2)
  have hhigh (Y : CoefficientSpace 11) := and_iff_right_of_imp
    (fun h : regularBranch A (ℓ (q j)) (g j) Y => branch_high h)
  simp_rw [fun Y => (heq Y j).trans (and_congr_right' (hhigh Y))]
  rw [Set.setOf_and]
  exact (measurableSet_coarseLowLinearSelected _ _ _ _ _ _ _ _ _ _ _ _ _ _).inter
    (branch_measurable A _ _)

#print axioms branch_high
#print axioms branch_measurable
#print axioms allocation_measurable
end PaperII.LVChart
end
