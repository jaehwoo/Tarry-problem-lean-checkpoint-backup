import RegularOrdinarySheets
import OrderedCutFamily
import PaperILean.FiniteDefinableSelection

/-! Ownership of corrected frames before shell peeling, including coincident
sheets, isolated parameter values, repeated cuts and ties at midpoints. -/

noncomputable section
namespace PaperI.RegularPieceOwnership

open Set FirstOrder Filter RegularOrdinarySheets RegularCutFamily
open scoped Topology
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

private def packIndex {ρ : Type} (j : Fin 6) : ((ρ ⊕ Unit) ⊕ Fin 6) → (ρ ⊕ Fin 6) :=
  Sum.elim (Sum.elim Sum.inl (fun _ => Sum.inr j)) Sum.inr

private def sheetTest {ρ : Type} {W : Set ((ρ ⊕ Fin 6) → ℝ)} {j : Fin 6}
    (C : CylindricalFiniteGraphCover 6 univ (ordinarySheetRelation W j)) (i : Fin C.count) :
    Set ((ρ ⊕ Fin 6) → ℝ) :=
  {z | z ∘ packIndex j ∈ selectedFunctionGraph (C.domain i) (C.sectionMap i)}

/-- Priority over the actual sheet graphs; evaluating only domain membership
would conflate different corrected frames above the same ordinary coordinate. -/
def ownedSheet {ρ : Type} {W : Set ((ρ ⊕ Fin 6) → ℝ)} {j : Fin 6}
    (C : CylindricalFiniteGraphCover 6 univ (ordinarySheetRelation W j)) (i : Fin C.count) :
    Set ((ρ ⊕ Fin 6) → ℝ) := firstFiniteEligible (sheetTest C) Fin.val i

theorem measurableSet_ownedSheet {ρ : Type} [Fintype ρ] {W : Set ((ρ ⊕ Fin 6) → ℝ)} {j : Fin 6}
    (C : CylindricalFiniteGraphCover 6 univ (ordinarySheetRelation W j))
    (hQE : PublishedRealSemialgebraicity) (i : Fin C.count) : MeasurableSet (ownedSheet C i) := by
  have h (i : Fin C.count) : (univ : Set ℝ).Definable Language.ring (sheetTest C i) :=
    (hasPolynomialSignDescription_definable (C.graph_sign i)).preimage_comp (packIndex j)
  convert hasPolynomialSignDescription_borel
    (hQE.finite_sign_description _ (firstFiniteEligible_definable _ Fin.val h i))
  exact BorelSpace.measurable_eq

theorem existsUnique_ownedSheet {ρ : Type} {W : Set ((ρ ⊕ Fin 6) → ℝ)} {j : Fin 6}
    (C : CylindricalFiniteGraphCover 6 univ (ordinarySheetRelation W j))
    (z : (ρ ⊕ Fin 6) → ℝ) (hz : z ∈ W) : ∃! i, z ∈ ownedSheet C i := by
  let x := z ∘ Sum.inl
  let g := z ∘ Sum.inr
  let p : ρ ⊕ Unit → ℝ := Sum.elim x (fun _ => g j)
  have hw : g ∈ projectionFiber (ordinarySheetRelation W j) p := by
    change (Sum.elim p g ∘ _) ∈ W ∧ _ = _
    have he : Sum.elim p g ∘ Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr = z := by
      funext l; cases l <;> rfl
    exact ⟨he ▸ hz,rfl⟩
  obtain ⟨i,hp,hg⟩ := (C.cover p (mem_univ p) g).mp hw
  have hproj : (fun a => (z ∘ packIndex j) (Sum.inl a)) = p := by
    funext a; cases a <;> rfl
  have hi : z ∈ sheetTest C i := by
    change (fun a => (z ∘ packIndex j) (Sum.inl a)) ∈ C.domain i ∧
      C.sectionMap i (fun a => (z ∘ packIndex j) (Sum.inl a)) = g
    rw [hproj]
    exact ⟨hp,hg.symm⟩
  obtain ⟨i,ho⟩ := firstFiniteEligible_exists (sheetTest C) Fin.val ⟨i,hi⟩
  exact ⟨i,ho,fun _ h => firstFiniteEligible_unique Fin.val_injective h ho⟩

/-- A cut value is a singleton owner. Otherwise a gap has two ordinary halves,
with left priority at its midpoint. -/
abbrev CutLabel (n : ℕ) := Fin (n+2) ⊕ (Fin (n+1) × Bool)

def cutTest {X : Type*} {n : ℕ} (c : Fin (n+2) → X → ℝ) (t : X → ℝ) :
    CutLabel n → Set X
  | .inl i => {x | c i x = t x}
  | .inr (i, right) => {x | t x ∈ Ioo (c i.castSucc x) (c i.succ x) ∧
      if right then (c i.castSucc x + c i.succ x) / 2 < t x
      else t x ≤ (c i.castSucc x + c i.succ x) / 2}

def ownedCut {X : Type*} {n : ℕ} (c : Fin (n+2) → X → ℝ) (t : X → ℝ)
    (l : CutLabel n) : Set X :=
  firstFiniteEligible (cutTest c t) (fun l => (Fintype.equivFin (CutLabel n) l).val) l

private theorem measurableSet_first {X I : Type*} [MeasurableSpace X] [Fintype I]
    (S : I → Set X) (rank : I → ℕ) (hS : ∀ i, MeasurableSet (S i)) (i : I) :
    MeasurableSet (firstFiniteEligible S rank i) := by
  have hh (j : I) : MeasurableSet {x | rank j < rank i → x ∉ S j} := by
    by_cases h : rank j < rank i
    · simpa only [h,true_implies] using (hS j).compl
    · simpa only [h,false_implies,setOf_true] using (MeasurableSet.univ : MeasurableSet (univ : Set X))
  have he : firstFiniteEligible S rank i = S i ∩ ⋂ j, {x | rank j < rank i → x ∉ S j} := by
    ext x; simp [firstFiniteEligible]
  rw [he]
  exact (hS i).inter (MeasurableSet.iInter hh)

theorem measurableSet_ownedCut {X : Type*} [MeasurableSpace X] {n : ℕ}
    (c : Fin (n+2) → X → ℝ) (t : X → ℝ) (hc : ∀ i, Measurable (c i)) (ht : Measurable t)
    (l : CutLabel n) : MeasurableSet (ownedCut c t l) := by
  apply measurableSet_first
  rintro (i | ⟨i,b⟩)
  · exact measurableSet_eq_fun (hc i) ht
  · have hg := (measurableSet_lt (hc i.castSucc) ht).inter (measurableSet_lt ht (hc i.succ))
    have hm := ((hc i.castSucc).add (hc i.succ)).div_const 2
    cases b
    · exact hg.inter (measurableSet_le ht hm)
    · exact hg.inter (measurableSet_lt hm ht)

theorem existsUnique_ownedCut {X : Type*} {n : ℕ} (c : Fin (n+2) → X → ℝ)
    (t : X → ℝ) (x : X) (hc : Monotone (fun i => c i x))
    (hx : t x ∈ Icc (c 0 x) (c (Fin.last (n+1)) x)) : ∃! l, x ∈ ownedCut c t l := by
  have hex : ∃ l, x ∈ cutTest c t l := by
    by_cases h : ∃ i, c i x = t x
    · obtain ⟨i,hi⟩ := h
      exact ⟨.inl i, hi⟩
    · have hne (i) : t x ≠ c i x := fun he => h ⟨i,he.symm⟩
      obtain ⟨i,hg,_⟩ := (unique_gap_iff (fun i => c i x) hc (t x)).mpr
        ⟨⟨0,lt_of_le_of_ne hx.1 (hne _).symm⟩,⟨_,lt_of_le_of_ne hx.2 (hne _)⟩,hne⟩
      by_cases hm : t x ≤ (c i.castSucc x + c i.succ x)/2
      · exact ⟨.inr (i,false), hg, hm⟩
      · exact ⟨.inr (i,true), hg, lt_of_not_ge hm⟩
  let rank (l : CutLabel n) := (Fintype.equivFin (CutLabel n) l).val
  obtain ⟨l,hl⟩ := firstFiniteEligible_exists (cutTest c t) rank hex
  exact ⟨l,hl,fun _ h => firstFiniteEligible_unique
    (Fin.val_injective.comp (Fintype.equivFin (CutLabel n)).injective) h hl⟩

/-- In a sorted table, an owned cut value always receives a singleton label.
This also covers all-padding tables and repeated endpoints. -/
theorem singleton_owner_at_cut {X : Type*} {n : ℕ} (c : Fin (n+2) → X → ℝ)
    (t : X → ℝ) {x : X} (hc : Monotone (fun i => c i x))
    (hit : ∃ k, c k x = t x) {l : CutLabel n} (hl : x ∈ ownedCut c t l) :
    ∃ i, l = .inl i ∧ c i x = t x := by
  rcases l with i | ⟨i,b⟩
  · exact ⟨i,rfl,hl.1⟩
  · obtain ⟨k,hk⟩ := hit
    have hg : t x ∈ Ioo (c i.castSucc x) (c i.succ x) := hl.1.1
    by_cases h : k ≤ i.castSucc
    · exact False.elim ((not_le_of_gt hg.1) (hk ▸ hc h))
    · have h' : i.succ ≤ k := not_le.mp h
      exact False.elim ((not_le_of_gt hg.2) (hk ▸ hc h'))

/-- An isolated retained point of any scalar sheet domain occurs in its
frontier, hence is one of the cuts indexed by the domain-frontier rule. -/
theorem isolated_scalar_mem_frontier (V : Set ℝ) (s : ℝ) (hs : s ∈ V)
    (hiso : ∀ᶠ y in 𝓝 s, y ∈ V → y = s) : s ∈ frontier V := by
  refine ⟨subset_closure hs, ?_⟩
  intro h
  have hnear : ∀ᶠ y in 𝓝 s, y ∈ V := mem_interior_iff_mem_nhds.mp h
  have hpoint : ({s} : Set ℝ) ∈ 𝓝 s := by
    filter_upwards [hiso,hnear] with y hy hy'
    exact hy hy'
  have hi := mem_interior_iff_mem_nhds.mpr hpoint
  rw [interior_singleton] at hi
  exact hi

/-- A pair of labels gives one corrected-frame owner, with Borel fibers on
the original space whenever the I1424 corrected readout has Borel pullbacks. -/
theorem corrected_sheet_and_cut_ownership
    {ρ : Type} [Fintype ρ] {W : Set ((ρ ⊕ Fin 6) → ℝ)} {j : Fin 6}
    (C : CylindricalFiniteGraphCover 6 univ (ordinarySheetRelation W j))
    (hQE : PublishedRealSemialgebraicity) (n : Fin C.count → ℕ)
    (cuts : (i : Fin C.count) → Fin (n i + 2) → (ρ → ℝ) → ℝ)
    (hcuts : ∀ i a, Measurable (cuts i a)) (hsort : ∀ i p, Monotone (fun a => cuts i a p))
    {X : Type*} [MeasurableSpace X] (D : Set X) (readout : D → (ρ ⊕ Fin 6) → ℝ)
    (hpre : ∀ B, MeasurableSet B → MeasurableSet {x | ∃ h : x ∈ D, readout ⟨x,h⟩ ∈ B})
    (hin : ∀ x : D, readout x ∈ W)
    (hspan : ∀ (x : D) i, readout x ∈ ownedSheet C i →
      readout x (Sum.inr j) ∈ Icc (cuts i 0 (readout x ∘ Sum.inl))
        (cuts i (Fin.last (n i+1)) (readout x ∘ Sum.inl))) :
    ∃ owner : (Σ i, CutLabel (n i)) → Set X,
      (∀ l, MeasurableSet (owner l)) ∧
      (∀ x, x ∈ D ↔ ∃! l, x ∈ owner l) ∧
      ∀ l x, x ∈ owner l ↔ ∃ h : x ∈ D, readout ⟨x,h⟩ ∈ ownedSheet C l.1 ∧
        readout ⟨x,h⟩ ∈ ownedCut (fun a z => cuts l.1 a (z ∘ Sum.inl)) (fun z => z (Sum.inr j)) l.2 := by
  let Z := (ρ ⊕ Fin 6) → ℝ
  let c (i : Fin C.count) (a : Fin (n i+2)) (z : Z) := cuts i a (z ∘ Sum.inl)
  let t (z : Z) := z (Sum.inr j)
  let H (l : Σ i, CutLabel (n i)) := ownedSheet C l.1 ∩ ownedCut (c l.1) t l.2
  let owner (l : Σ i, CutLabel (n i)) := {x | ∃ h : x ∈ D, readout ⟨x,h⟩ ∈ H l}
  refine ⟨owner, fun l => hpre _ ((measurableSet_ownedSheet C hQE _).inter
    (measurableSet_ownedCut _ _ (fun a => (hcuts l.1 a).comp
      (measurable_pi_lambda _ (fun i => measurable_pi_apply (Sum.inl i)))) (measurable_pi_apply _) _)), ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      let z := readout ⟨x,hx⟩
      obtain ⟨i,hi,his⟩ := existsUnique_ownedSheet C z (hin _)
      obtain ⟨l,hl,hls⟩ := existsUnique_ownedCut (c i) t z (hsort i _) (hspan ⟨x,hx⟩ i hi)
      refine ⟨⟨i,l⟩,⟨hx,hi,hl⟩,?_⟩
      rintro ⟨i',l'⟩ ⟨_,hi',hl'⟩
      obtain rfl := his i' hi'
      rw [hls l' hl']
    · rintro ⟨_,⟨hx,_⟩,_⟩
      exact hx
  · exact fun _ _ => Iff.rfl

#print axioms measurableSet_ownedSheet
#print axioms existsUnique_ownedSheet
#print axioms measurableSet_ownedCut
#print axioms existsUnique_ownedCut
#print axioms singleton_owner_at_cut
#print axioms isolated_scalar_mem_frontier
#print axioms corrected_sheet_and_cut_ownership

end PaperI.RegularPieceOwnership
