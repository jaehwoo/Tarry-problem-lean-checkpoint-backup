import PaperILean.CorridorBandFiber
import PaperILean.GraphDerivativeDefinability

open Set FirstOrder
local instance instCompatibleRealCorridorBandRank : FirstOrder.Ring.CompatibleRing ℝ := FirstOrder.Ring.compatibleRingOfRing ℝ

noncomputable section

namespace PaperI.CorridorBands

private abbrev RD {α : Type*} (S : Set (α → ℝ)) := (univ : Set ℝ).Definable Language.ring S

theorem rankedScalar_definable_at {α β : Type*} (A : Set (α ⊕ Unit → ℝ)) (hA : RD A)
    (p : α → β) (a : β) :
    RD {v : β → ℝ | Sum.elim (v ∘ p) (fun _ => v a) ∈ A} := by
  convert hA.preimage_comp (Sum.elim p (fun _ => a)) using 1
  ext v
  simp only [mem_setOf_eq,mem_preimage]
  have h : Sum.elim (v ∘ p) (fun _ : Unit => v a) = v ∘ Sum.elim p (fun _ : Unit => a) := by
    funext i
    cases i <;> rfl
  rw [h]

private theorem definable_lt {α : Type*} [Finite α] (a b : α) :
    RD {v : α → ℝ | v a < v b} := by
  simpa only [MvPolynomial.eval_X] using
    (realPolynomial_lt_definable (MvPolynomial.X a) (MvPolynomial.X b))

private theorem definable_finite_all {α ι : Type*} [Finite α] [Fintype ι]
    (P : ι → (α → ℝ) → Prop) (h : ∀ i, RD {v | P i v}) :
    RD {v | ∀ i, P i v} :=
  realDefinable_finite_all h

/-- The ordered frontier of the actual vertical fiber. Each rank is specified
by the existence of a strictly ordered tuple of that size below the point. -/
def HasFrontierPredecessors {α : Type*} (A : Set (α ⊕ Unit → ℝ))
    (p : α → ℝ) (x : ℝ) (n : ℕ) : Prop :=
  ∃ f : Fin n → ℝ, StrictMono f ∧
    ∀ i, f i < x ∧ f i ∈ frontier (scalarProjectionFiber A p)

private theorem hasFrontierPredecessors_definable {α : Type*} [Finite α]
    {A : Set (α ⊕ Unit → ℝ)} (hA : RD A) (n : ℕ) :
    RD {v : α ⊕ Unit → ℝ |
      HasFrontierPredecessors A (v ∘ Sum.inl) (v (Sum.inr ())) n} := by
  classical
  let β := α ⊕ Unit
  let X : β ⊕ Fin n := Sum.inl (Sum.inr ())
  let P : α → β ⊕ Fin n := Sum.inl ∘ Sum.inl
  have hstrict : RD {v : β ⊕ Fin n → ℝ | StrictMono (fun i => v (Sum.inr i))} := by
    apply definable_finite_all
    intro i
    apply definable_finite_all
    intro j
    by_cases h : i < j
    · simp only [h,true_implies]
      exact definable_lt (Sum.inr i) (Sum.inr j)
    · convert (definable_univ : RD (univ : Set (β ⊕ Fin n → ℝ))) using 1
      ext v
      simp [h]
  have hpoint : RD {v : β ⊕ Fin n → ℝ | ∀ i, v (Sum.inr i) < v X ∧
      v (Sum.inr i) ∈ frontier (scalarProjectionFiber A (v ∘ P))} := by
    apply definable_finite_all
    intro i
    have hF := rankedScalar_definable_at (scalarFrontierRelation A)
      (scalarFrontierRelation_definable hA) P (Sum.inr i)
    have hF' : RD {v : β ⊕ Fin n → ℝ |
      v (Sum.inr i) ∈ frontier (scalarProjectionFiber A (v ∘ P))} := by
      exact hF
    exact (definable_lt (Sum.inr i) X).inter hF'
  exact realDefinable_exists (hstrict.inter hpoint)

/-- An exact frontier rank relation is jointly first-order. No pointwise choice
of a frontier enumeration enters the final parameter-dependent label. -/
def FrontierRank {α : Type*} (A : Set (α ⊕ Unit → ℝ)) (n : ℕ) :
    Set (α ⊕ Unit → ℝ) :=
  {v | v ∈ scalarFrontierRelation A ∧
    HasFrontierPredecessors A (v ∘ Sum.inl) (v (Sum.inr ())) n ∧
    ¬ HasFrontierPredecessors A (v ∘ Sum.inl) (v (Sum.inr ())) (n+1)}

theorem frontierRank_definable {α : Type*} [Finite α]
    {A : Set (α ⊕ Unit → ℝ)} (hA : RD A) (n : ℕ) :
    RD (FrontierRank A n) :=
  (scalarFrontierRelation_definable hA).inter
    ((hasFrontierPredecessors_definable hA n).inter
      (hasFrontierPredecessors_definable hA (n+1)).compl)

private theorem hasFrontierPredecessors_iff_card {α : Type*} {A : Set (α ⊕ Unit → ℝ)}
    {p : α → ℝ} {x : ℝ}
    (hfinite : (frontier (scalarProjectionFiber A p)).Finite) (n : ℕ) :
    HasFrontierPredecessors A p x n ↔ n ≤ (hfinite.toFinset.filter (· < x)).card := by
  classical
  let S := hfinite.toFinset.filter (· < x)
  constructor
  · rintro ⟨f,hf,hmem⟩
    let g : Fin n → S := fun i => ⟨f i, Finset.mem_filter.mpr
      ⟨hfinite.mem_toFinset.mpr (hmem i).2,(hmem i).1⟩⟩
    have hg : Function.Injective g := fun _ _ h => hf.injective (congrArg Subtype.val h)
    simpa using (Fintype.card_le_of_injective g hg)
  · intro hn
    let e := S.orderEmbOfFin rfl
    let f := fun i : Fin n => e (Fin.castLE hn i)
    refine ⟨f,fun _ _ hi => e.strictMono hi,?_⟩
    intro i
    obtain ⟨hm,hlt⟩ := Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl (Fin.castLE hn i))
    exact ⟨hlt,hfinite.mem_toFinset.mp hm⟩

theorem frontierRank_realize {α : Type*} {A : Set (α ⊕ Unit → ℝ)}
    {p : α → ℝ} {x : ℝ} (hfinite : (frontier (scalarProjectionFiber A p)).Finite) (n : ℕ) :
    Sum.elim p (fun _ => x) ∈ FrontierRank A n ↔
      x ∈ frontier (scalarProjectionFiber A p) ∧
      (hfinite.toFinset.filter (· < x)).card = n := by
  change (x ∈ frontier (scalarProjectionFiber A p) ∧ HasFrontierPredecessors A p x n ∧
    ¬ HasFrontierPredecessors A p x (n+1)) ↔ _
  rw [hasFrontierPredecessors_iff_card hfinite n,hasFrontierPredecessors_iff_card hfinite (n+1)]
  exact and_congr_right fun _ => ⟨fun h => by omega,fun h => by omega⟩

theorem frontierRank_exists {α : Type*} {A : Set (α ⊕ Unit → ℝ)}
    {p : α → ℝ} {x : ℝ} {N : ℕ}
    (hfinite : (frontier (scalarProjectionFiber A p)).Finite)
    (hN : hfinite.toFinset.card ≤ N) (hx : x ∈ frontier (scalarProjectionFiber A p)) :
    ∃ n : Fin N, Sum.elim p (fun _ => x) ∈ FrontierRank A n.val := by
  classical
  let S := hfinite.toFinset
  let R := S.filter (· < x)
  have hxS : x ∈ S := hfinite.mem_toFinset.mpr hx
  have hlt : R.card < S.card := by
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.filter_subset _ _,?_⟩
    intro h
    have hbad : x ∈ R := h.symm ▸ hxS
    exact (lt_irrefl x) (Finset.mem_filter.mp hbad).2
  exact ⟨⟨R.card,hlt.trans_le hN⟩,(frontierRank_realize hfinite _).mpr ⟨hx,rfl⟩⟩

theorem frontierRank_unique {α : Type*} {A : Set (α ⊕ Unit → ℝ)}
    {p : α → ℝ} {x y : ℝ} {n : ℕ}
    (hfinite : (frontier (scalarProjectionFiber A p)).Finite)
    (hx : Sum.elim p (fun _ => x) ∈ FrontierRank A n)
    (hy : Sum.elim p (fun _ => y) ∈ FrontierRank A n) :
    x = y := by
  classical
  have hx' := (frontierRank_realize hfinite n).mp hx
  have hy' := (frontierRank_realize hfinite n).mp hy
  have hlt (a b : ℝ) (hab : a < b) (ha : a ∈ frontier (scalarProjectionFiber A p)) :
      (hfinite.toFinset.filter (· < a)).card < (hfinite.toFinset.filter (· < b)).card := by
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨?_,?_⟩
    · intro q hq
      obtain ⟨hmem,hq⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨hmem,hq.trans hab⟩
    · intro h
      have ha' : a ∈ hfinite.toFinset.filter (· < b) :=
        Finset.mem_filter.mpr ⟨hfinite.mem_toFinset.mpr ha,hab⟩
      rw [← h] at ha'
      exact (lt_irrefl a) (Finset.mem_filter.mp ha').2
  rcases lt_trichotomy x y with h | h | h
  · exact False.elim ((ne_of_lt (hlt x y h hx'.1)) (hx'.2.trans hy'.2.symm))
  · exact h
  · exact False.elim ((ne_of_lt (hlt y x h hy'.1)) (hy'.2.trans hx'.2.symm))

end PaperI.CorridorBands
