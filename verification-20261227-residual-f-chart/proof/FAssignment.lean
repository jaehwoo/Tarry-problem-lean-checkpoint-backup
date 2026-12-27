import PivotChoice
import QuarticSlots

/-! II746, II873, II880. Restrict the common preparation to the original
indices in the residual region. All counts use the same receiving pieces
and RQ bins, including when the original frame map has repetitions. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperI.ChartSelection
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic PaperII.DChart
open scoped Classical
namespace PaperII.FChart

variable {P δ τ β : ℝ} {T : Parameters 4} {r m a b v : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}
    {ι ρ : Type}

/-- The fifth singular value is tested at the domain threshold. -/
def envelope (κ K u : ℝ) (S : AugmentedState 4) : Prop :=
  κ ≤ augmentedOrbitSingularValues 4 S 4 ∧ secondary K u S

def residualMode : Mode 4 → Prop
  | .inl _ => False
  | .inr t => t.1 = .Tz ∨ t.1 = .A ∨ t.1 = .Ty

theorem secondary_assigned
    (hres : Result T (mixedAgenda 4) r m a b v 24 τ β P δ F A)
    (x : Input 4) (i : Mode 4) (hx : x ∈ A.E i) :
    secondary (P^T.rank) ((P^b)⁻¹) (current x) ↔ residualMode i := by
  have h := pivot_tests hres x i hx
  rcases i with f | ⟨c,l⟩
  · exact ⟨fun hs => (not_lt.mpr h) hs.1,False.elim⟩
  cases c with
  | D =>
    exact ⟨fun hs => False.elim ((not_lt.mpr h.2) hs.2),
      fun hr => by simp [residualMode] at hr⟩
  | Tz => exact ⟨fun _ => Or.inl rfl,fun _ => h.1⟩
  | A => exact ⟨fun _ => Or.inr (Or.inl rfl),fun _ => h.1.1⟩
  | Ty => exact ⟨fun _ => Or.inr (Or.inr rfl),fun _ => h.1.1⟩

theorem secondary_iff
    (hres : Result T (mixedAgenda 4) r m a b v 24 τ β P δ F A)
    (x : Input 4) (hd : x ∈ domain 4 (P^a) (P^(a+1)*δ⁻¹)) :
    secondary (P^T.rank) ((P^b)⁻¹) (current x) ↔
      ∃ t : Five 4, (t.1 = .Tz ∨ t.1 = .A ∨ t.1 = .Ty) ∧ x ∈ A.E (.inr t) := by
  constructor
  · intro hs
    obtain ⟨i,hi⟩ := ((A.unique x).mp hd).exists
    have h := (secondary_assigned hres x i hi).mp hs
    cases i with
    | inl f => exact False.elim h
    | inr t => exact ⟨t,h,hi⟩
  · rintro ⟨t,ht,hx⟩
    exact (secondary_assigned hres x _ hx).mpr ht

def residualBin (A : Universal F (P^a)) (q : ι → ρ) (x : ι → Input 4)
    (l : ρ × Piece F) (j : ι) : Prop :=
  receiveBin A q x l j ∧ residualMode l.2.1

theorem received_envelope
    (hres : Result T (mixedAgenda 4) r m a b v 24 τ β P δ F A)
    {q : ι → ρ} {x : ι → Input 4} {l : ρ × Piece F} {j : ι}
    (hj : receiveBin A q x l j) :
    envelope ((P^a)⁻¹) (P^T.rank) ((P^b)⁻¹) (current (x j)) ↔ residualMode l.2.1 := by
  have he := A.valid_mode l.2.1 l.2.2 (x j) hj.2
  exact (and_iff_right (A.legal _ _ he).1.2.2).trans (secondary_assigned hres (x j) _ he)

theorem envelope_iff
    (hres : Result T (mixedAgenda 4) r m a b v 24 τ β P δ F A)
    (q : ι → ρ) (x : ι → Input 4) (j : ι)
    (hcov : (P^a)⁻¹ ≤ augmentedOrbitSingularValues 4 (current (x j)) 4 →
      ∃! l, receiveBin A q x l j) :
    envelope ((P^a)⁻¹) (P^T.rank) ((P^b)⁻¹) (current (x j)) ↔
      ∃! l, residualBin A q x l j := by
  constructor
  · intro h
    obtain ⟨l,hl,hu⟩ := hcov h.1
    exact ⟨l,⟨hl,(received_envelope hres hl).mp h⟩,fun i hi => hu i hi.1⟩
  · rintro ⟨l,⟨hl,hm⟩,_⟩
    exact (received_envelope hres hl).mpr hm

/-- Regroup the original labels without quotienting by the frame map.
The finite set of nonempty pieces works for every choice of weights. -/
theorem original_grouping {Γ : Type} (J : Finset ι) (R : Γ → ι → Prop)
    (hc : ∀ j ∈ J, ∃! l, R l j) :
    ∃ L : Finset Γ, (∀ l, l ∈ L ↔ ∃ j ∈ J, R l j) ∧
      ∀ {M : Type} [AddCommMonoid M] (W : ι → M),
        ∑ j ∈ J, W j = ∑ l ∈ L, ∑ j ∈ J.filter (R l), W j := by
  let p := fun j : ↥J => (hc j j.property).exists.choose
  have hp (j : ↥J) : R (p j) j := (hc j j.property).exists.choose_spec
  have hi (j : ↥J) : p j ∈ J.attach.image p :=
    Finset.mem_image_of_mem p (Finset.mem_attach _ j)
  refine ⟨J.attach.image p,?_,?_⟩
  · intro l
    constructor
    · intro hl
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hl
      exact ⟨j,j.property,hp j⟩
    · rintro ⟨j,hj,hl⟩
      rw [(hc j hj).unique hl (hp ⟨j,hj⟩)]
      exact hi _
  · intro M _ W
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [Finset.sum_eq_single_of_mem (p ⟨j,hj⟩) (hi _)]
    · exact (if_pos (hp ⟨j,hj⟩)).symm
    · intro l _ hne
      exact if_neg fun hl => hne ((hc j hj).unique hl (hp ⟨j,hj⟩))

variable {d₁ Λ : ℝ} {n c : ℕ}

/-- Count before passing to any image of the label set. -/
theorem residual_count (hcnt : BinCounts (ρ:=ρ) A P d₁ 24 n c)
    (q : ι → ρ) (S : ρ → AugmentedState 4) (g : ι → Gp)
    (J : Finset ι) (hΛ : 0 ≤ Λ) (hp : BinPacking q g J Λ 24)
    (I : Finset ι) (hs : I ⊆ J) (l : ρ × Piece F) :
    let x := fun j => input (S (q j)) (g j)
    ((I.filter (residualBin A q x l)).card : ℝ) ≤
      P^n * Λ * GlobalChart.length l.2 := by
  intro x
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
    (hcnt.count q S g J Λ hΛ hp l)
  intro j hj
  obtain ⟨hj,hh,_⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hs hj,hh⟩

/-- One scale roster suffices simultaneously for all coefficient values.
Instantiate the uniform scale count on the entire bin-input product. -/
theorem residual_scale {Y : Type} (hcnt : BinCounts (ρ:=ρ) A P d₁ 24 n c)
    (q : ι → ρ) (x : Y → ι → Input 4) (R : Y → ι → Prop) (e : Option ℕ) :
    let H := {l : ρ × Piece F | level l.2 = e ∧ ∃ y j, R y j ∧ residualBin A q (x y) l j}
    H.Finite ∧ (H.ncard : ℝ) ≤ P^c * (1+Real.log P+Real.log d₁⁻¹)^c := by
  intro H
  let V := {l : ρ × Piece F | level l.2 = e ∧
    ∃ z : ρ × Input 4, receiveBin A Prod.fst Prod.snd l z}
  have hs : H ⊆ V := by
    rintro l ⟨he,y,j,_,hj,_⟩
    exact ⟨he,(q j,x y j),hj⟩
  obtain ⟨hf,hh⟩ := hcnt.scale (ι:=ρ × Input 4) Prod.fst Prod.snd e
  exact ⟨hf.subset hs,(Nat.cast_le.mpr (Set.ncard_le_ncard hs hf)).trans hh⟩

/-- The original fine affine catalogue, restricted to II746. The three
published inputs enter only through the common preparation. -/
theorem residual_catalogue
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (m r a b v : ℕ) (τ β : ℝ) (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a) :
    ∃ T : Parameters 4, ∃ c E : ℕ, 0 < T.width ∧ a ≤ T.rank ∧ T.rank ≤ T.grid ∧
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
        Result T (mixedAgenda 4) r (m-1) a b v 24 τ β P ε F A ∧
        BinCounts (ρ := RQBins.Bin ε) A P (d.val 0) 24 T.piecePower c ∧
        (∀ j, IncFrame.Data (ℓ (q j)) (coarseIndexCenter L θ hL γ ⟨d,j.val⟩)
          (coarseIndexFrame L θ hL ⟨d,j.val⟩).val (g j) (B j)) ∧
        BinPacking q g Finset.univ Λ 24 ∧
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
            ∑ j ∈ I Y, W j = ∑ l ∈ D, ∑ j ∈ (I Y).filter (residualBin A q (x Y) l), W j := by
  obtain ⟨T,c,E,hw,h1,h2,h3,h4,hcat⟩ :=
    catalogue_assignment hCAD hCell hQE 4 m r a b v τ β (mixedAgenda 4) (by decide) hm hr ha
  refine ⟨T,c,E,hw,h1,h2,h3,h4,?_⟩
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
    exact envelope_iff hres q (x Y) j (by rw [heq]; exact (hcov Y hY j hj).2)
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

#print axioms secondary_assigned
#print axioms secondary_iff
#print axioms received_envelope
#print axioms envelope_iff
#print axioms original_grouping
#print axioms residual_count
#print axioms residual_scale
#print axioms residual_catalogue
end PaperII.FChart
