import PaperILean.CorridorBandPartition
import PaperILean.PublishedPiecewiseNashExtensions

/-! Actual endpoint graphs of consecutive vertical slots in Paper I I1140. -/

namespace PaperI.CorridorBands

open Set FirstOrder Filter
open scoped Topology
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {α : Type*} (S : Set (α → ℝ)) := (univ : Set ℝ).Definable Language.ring S

theorem rankedFiberCell_actual_shape {α : Type*} {A : Set (α ⊕ Unit → ℝ)}
    {p : α → ℝ} {n : ℕ} {gap : Bool}
    (hfinite : (frontier (scalarProjectionFiber A p)).Finite)
    (hne : (scalarProjectionFiber (RankedFiberCell A n gap) p).Nonempty) :
    if gap then ∃ l r : ℝ, l < r ∧ scalarProjectionFiber (RankedFiberCell A n gap) p = Ioo l r
    else ∃ y : ℝ, scalarProjectionFiber (RankedFiberCell A n gap) p = {y} := by
  obtain ⟨y,hy⟩ := hne
  cases gap
  · refine ⟨y, ?_⟩
    ext x
    change (_ ∧ Sum.elim p (fun _ => x) ∈ FrontierRank A n) ↔ x ∈ {y}
    constructor
    · intro hx
      exact frontierRank_unique hfinite hx.2 hy.2
    · intro hx
      rw [mem_singleton_iff] at hx
      subst x
      exact hy
  · change ∃ l r : ℝ, l < r ∧
        scalarProjectionFiber (RankedFiberCell A n true) p = Ioo l r
    change y ∈ scalarProjectionFiber A p ∧ ∃ l r : ℝ,
        Sum.elim p (fun _ => l) ∈ FrontierRank A n ∧
        r ∈ frontier (scalarProjectionFiber A p) ∧
        Disjoint (Ioo l r) (frontier (scalarProjectionFiber A p)) ∧ y ∈ Ioo l r at hy
    obtain ⟨hyA,l,r,hl,hr,hd,hy⟩ := hy
    have hlr := hy.1.trans hy.2
    have hopen : Ioo l r ⊆ scalarProjectionFiber A p := by
      have hsub : Ioo l r ⊆ interior (scalarProjectionFiber A p) ∪
          interior (scalarProjectionFiber A p)ᶜ := by
        intro x hx
        by_cases hi : x ∈ interior (scalarProjectionFiber A p)
        · exact Or.inl hi
        · apply Or.inr
          rw [interior_compl]
          exact fun hc => disjoint_left.mp hd hx ⟨hc,hi⟩
      have hyInt : y ∈ interior (scalarProjectionFiber A p) := by
        rcases hsub hy with h | h
        · exact h
        · exact (interior_subset h hyA).elim
      have hdis : Disjoint (interior (scalarProjectionFiber A p))
          (interior (scalarProjectionFiber A p)ᶜ) :=
        disjoint_left.mpr fun _ hx hx' => interior_subset hx' (interior_subset hx)
      exact (isPreconnected_Ioo.subset_left_of_subset_union isOpen_interior isOpen_interior
        hdis hsub ⟨y,hy,hyInt⟩).trans interior_subset
    refine ⟨l,r,hlr,?_⟩
    ext x
    change (x ∈ scalarProjectionFiber A p ∧ ∃ l' r' : ℝ,
        Sum.elim p (fun _ => l') ∈ FrontierRank A n ∧
        r' ∈ frontier (scalarProjectionFiber A p) ∧
        Disjoint (Ioo l' r') (frontier (scalarProjectionFiber A p)) ∧ x ∈ Ioo l' r') ↔
        x ∈ Ioo l r
    constructor
    · rintro ⟨_,l',r',hl',hr',hd',hx⟩
      have he := frontierRank_unique hfinite hl' hl
      subst l'
      have hr'e : r' = r := by
        rcases lt_trichotomy r' r with h | h | h
        · exact (disjoint_left.mp hd ⟨hx.1.trans hx.2,h⟩ hr').elim
        · exact h
        · exact (disjoint_left.mp hd' ⟨hlr,h⟩ hr).elim
      rwa [hr'e] at hx
    · intro hx
      exact ⟨hopen hx,l,r,hl,hr,hd,hx⟩

def scalarEndpointRelation {α : Type*} (A : Set (α ⊕ Unit → ℝ))
    (upper : Bool) : Set (α ⊕ Unit → ℝ) :=
  {v | v ∈ scalarClosureRelation A ∧ ∀ x : ℝ, x ∈ closure (scalarProjectionFiber A (v ∘ Sum.inl)) →
    if upper then x ≤ v (Sum.inr ()) else v (Sum.inr ()) ≤ x}

theorem scalarEndpointRelation_definable {α : Type*} [Finite α]
    {A : Set (α ⊕ Unit → ℝ)} (hA : RD A) (upper : Bool) :
    RD (scalarEndpointRelation A upper) := by
  let β := (α ⊕ Unit) ⊕ Unit
  let t : β := Sum.inl (Sum.inr ())
  let x : β := Sum.inr ()
  let p : α → β := Sum.inl ∘ Sum.inl
  have hcl : RD {v : β → ℝ | v x ∈ closure (scalarProjectionFiber A (v ∘ p))} :=
    rankedScalar_definable_at (scalarClosureRelation A) (scalarClosureRelation_definable hA) p x
  have hle : RD {v : β → ℝ | if upper then v x ≤ v t else v t ≤ v x} := by
    cases upper
    · simpa only [Bool.false_eq_true,if_false,MvPolynomial.eval_X] using
        realPolynomial_le_definable (MvPolynomial.X t) (MvPolynomial.X x)
    · simpa only [if_true,MvPolynomial.eval_X] using
        realPolynomial_le_definable (MvPolynomial.X x) (MvPolynomial.X t)
  have hAll := realDefinable_forall (hcl.compl.union hle)
  apply (scalarClosureRelation_definable hA).inter ?_
  convert hAll using 1
  ext v
  simp only [mem_setOf_eq,mem_union,mem_compl_iff,not_or,Function.comp_def,
    p,t,x,Sum.elim_inl,Sum.elim_inr]
  constructor
  · intro h w
    by_cases hw : w () ∈ closure (scalarProjectionFiber A (v ∘ Sum.inl))
    · exact Or.inr (h (w ()) hw)
    · exact Or.inl hw
  · intro h w hw
    exact (h (fun _ => w)).resolve_left (not_not.mpr hw)

theorem scalarEndpointRelation_realize {α : Type*} (A : Set (α ⊕ Unit → ℝ))
    (p : α → ℝ) (upper : Bool) {l r y : ℝ}
    (h : closure (scalarProjectionFiber A p) = Icc l r) (hlr : l ≤ r) :
    Sum.elim p (fun _ => y) ∈ scalarEndpointRelation A upper ↔
      y = (if upper then r else l) := by
  change y ∈ closure (scalarProjectionFiber A p) ∧
    (∀ t ∈ closure (scalarProjectionFiber A p), if upper then t ≤ y else y ≤ t) ↔ _
  rw [h]
  cases upper
  · simp only [Bool.false_eq_true,if_false]
    exact ⟨fun hy => le_antisymm (hy.2 l ⟨le_rfl,hlr⟩) hy.1.1,
      fun hy => hy.symm ▸ ⟨⟨le_rfl,hlr⟩,fun _ ht => ht.1⟩⟩
  · simp only [if_true]
    exact ⟨fun hy => le_antisymm hy.1.2 (hy.2 r ⟨hlr,le_rfl⟩),
      fun hy => hy.symm ▸ ⟨⟨hlr,le_rfl⟩,fun _ ht => ht.2⟩⟩

theorem rankedFiberCell_endpoint_graph {α : Type*} {A : Set (α ⊕ Unit → ℝ)}
    {p : α → ℝ} {n : ℕ} {gap : Bool}
    (hfinite : (frontier (scalarProjectionFiber A p)).Finite)
    (hne : (scalarProjectionFiber (RankedFiberCell A n gap) p).Nonempty) (upper : Bool) :
    ∃ y, ∀ v : Unit → ℝ,
      Sum.elim p v ∈ scalarEndpointRelation (RankedFiberCell A n gap) upper ↔ v () = y := by
  have hshape := rankedFiberCell_actual_shape hfinite hne
  suffices ∃ l r, l ≤ r ∧ closure (scalarProjectionFiber (RankedFiberCell A n gap) p) = Icc l r by
    obtain ⟨l,r,hlr,h⟩ := this
    refine ⟨if upper then r else l, fun v => ?_⟩
    have hev : v = fun _ => v () := by funext i; cases i; rfl
    nth_rw 1 [hev]
    exact scalarEndpointRelation_realize _ _ upper h hlr
  cases gap
  · obtain ⟨y,hy⟩ := hshape
    exact ⟨y,y,le_rfl,by rw [hy,closure_singleton,Icc_self]⟩
  · obtain ⟨l,r,hlr,he⟩ := hshape
    exact ⟨l,r,hlr.le,by rw [he,closure_Ioo hlr.ne]⟩

/-- Local ambient analytic extensions of the actual extremum relation; the
selection is made once for the full joint graph. -/
theorem published_endpoint_analytic_pieces (hNash : PublishedPiecewiseNashExtensions)
    (hQE : PublishedRealSemialgebraicity) {α : Type} [Fintype α]
    {A : Set (α ⊕ Unit → ℝ)} (hA : RD A) (upper : Bool) :
    ∃ (n : ℕ) (V : Fin n → Set (α → ℝ)),
      (∀ i, HasPolynomialSignDescription (V i) ∧
        V i ⊆ uniqueGraphDomain (scalarEndpointRelation A upper) ∧
        HasLocalAnalyticExtensionOn (uniqueGraphValue (scalarEndpointRelation A upper)) (V i)) ∧
      ∀ x ∈ uniqueGraphDomain (scalarEndpointRelation A upper), ∃ i, x ∈ V i := by
  have hsign := hQE.finite_sign_description _
    (uniqueGraphRelation_definable (scalarEndpointRelation_definable hA upper))
  rw [uniqueGraphRelation_eq_graph] at hsign
  exact hNash.finite_analytic_pieces _ _ _ hsign

end

end PaperI.CorridorBands
