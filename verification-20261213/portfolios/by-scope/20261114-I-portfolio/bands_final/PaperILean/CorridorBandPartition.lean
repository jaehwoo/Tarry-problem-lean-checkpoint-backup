import PaperILean.CorridorBandRank

open Set FirstOrder

local instance instCompatibleRealCorridorBandPartition : FirstOrder.Ring.CompatibleRing ℝ := FirstOrder.Ring.compatibleRingOfRing ℝ

noncomputable section

namespace PaperI.CorridorBands

private abbrev RD {α : Type*} (S : Set (α → ℝ)) := (univ : Set ℝ).Definable Language.ring S

private theorem definable_coord_lt {α : Type*} [Finite α] (a b : α) :
    RD {v : α → ℝ | v a < v b} := by
  simpa only [MvPolynomial.eval_X] using
    (realPolynomial_lt_definable (MvPolynomial.X a) (MvPolynomial.X b))

private theorem definable_no_frontier_between {α β : Type*} [Finite α] [Finite β]
    {A : Set (α ⊕ Unit → ℝ)} (hA : RD A) (p : α → β) (l r : β) :
    RD {v : β → ℝ | Disjoint (Ioo (v l) (v r)) (frontier (scalarProjectionFiber A (v ∘ p)))} := by
  let β' := β ⊕ Unit
  let x : β' := Sum.inr ()
  let l' : β' := Sum.inl l
  let r' : β' := Sum.inl r
  let p' : α → β' := Sum.inl ∘ p
  have hf : RD {v : β' → ℝ | v x ∈ frontier (scalarProjectionFiber A (v ∘ p'))} :=
    rankedScalar_definable_at (scalarFrontierRelation A) (scalarFrontierRelation_definable hA) p' x
  have hbad := (definable_coord_lt l' x).inter ((definable_coord_lt x r').inter hf)
  convert (realDefinable_exists hbad).compl using 1
  ext v
  simp only [mem_setOf_eq, disjoint_left,mem_Ioo,mem_compl_iff,mem_inter_iff,
    l',r',x,p',Function.comp_def,Sum.elim_inl,Sum.elim_inr]
  constructor
  · intro h h'
    obtain ⟨w,hw₁,hw₂,hwf⟩ := h'
    exact h ⟨hw₁,hw₂⟩ hwf
  · intro h w hw hwf
    exact h ⟨fun _ => w,hw.1,hw.2,hwf⟩

/-- An indexed point or occupied interval of the actual vertical fiber. A gap
is indexed by the rank of its left endpoint and its unique right frontier
endpoint. The family is parameter-dependent, without any selected chart. -/
def RankedFiberCell {α : Type*} (A : Set (α ⊕ Unit → ℝ))
    (n : ℕ) (gap : Bool) : Set (α ⊕ Unit → ℝ) :=
  if gap then
    {v | v ∈ A ∧ ∃ l r : ℝ,
      Sum.elim (v ∘ Sum.inl) (fun _ => l) ∈ FrontierRank A n ∧
      r ∈ frontier (scalarProjectionFiber A (v ∘ Sum.inl)) ∧
      Disjoint (Ioo l r) (frontier (scalarProjectionFiber A (v ∘ Sum.inl))) ∧
      v (Sum.inr ()) ∈ Ioo l r}
  else A ∩ FrontierRank A n

theorem rankedFiberCell_definable {α : Type*} [Finite α]
    {A : Set (α ⊕ Unit → ℝ)} (hA : RD A) (n : ℕ) (gap : Bool) :
    RD (RankedFiberCell A n gap) := by
  cases gap
  · exact hA.inter (frontierRank_definable hA n)
  · let β := (α ⊕ Unit) ⊕ Fin 2
    let p : α → β := Sum.inl ∘ Sum.inl
    let x : β := Sum.inl (Sum.inr ())
    let l : β := Sum.inr 0
    let r : β := Sum.inr 1
    have hR := rankedScalar_definable_at (FrontierRank A n) (frontierRank_definable hA n) p l
    have hF : RD {v : β → ℝ | v r ∈ frontier (scalarProjectionFiber A (v ∘ p))} :=
      rankedScalar_definable_at (scalarFrontierRelation A) (scalarFrontierRelation_definable hA) p r
    have hN := definable_no_frontier_between hA p l r
    have hB := (definable_coord_lt l x).inter (definable_coord_lt x r)
    have hAll := realDefinable_exists (hR.inter (hF.inter (hN.inter hB)))
    unfold RankedFiberCell
    simp only [Bool.true_eq,ite_true]
    apply hA.inter ?_
    convert hAll using 1
    ext v
    simp only [mem_setOf_eq,mem_inter_iff,mem_Ioo,Function.comp_def,
      p,x,l,r,Sum.elim_inl,Sum.elim_inr]
    constructor
    · rintro ⟨l',r',hl,hr,hNo,hx⟩
      exact ⟨![l',r'],hl,hr,hNo,hx.1,hx.2⟩
    · rintro ⟨w,hl,hr,hNo,hxl,hxr⟩
      exact ⟨w 0,w 1,hl,hr,hNo,⟨hxl,hxr⟩⟩

private theorem ranked_gap_occupied {A : Set ℝ} {l r x : ℝ}
    (hl : l ∈ frontier A) (hr : r ∈ frontier A) (hdis : Disjoint (Ioo l r) (frontier A))
    (hx : x ∈ Ioo l r) (hA : x ∈ A) :
    OccupiedGap A l r := by
  have hmid : (l+r)/2 ∈ Ioo l r := ⟨by linarith [hx.1,hx.2],by linarith [hx.1,hx.2]⟩
  refine ⟨hl,hr,hx.1.trans hx.2,hdis,?_⟩
  have hsub : Ioo l r ⊆ interior A ∪ interior Aᶜ := by
    intro y hy
    by_cases hi : y ∈ interior A
    · exact Or.inl hi
    · apply Or.inr
      rw [interior_compl]
      exact fun hc => (disjoint_left.mp hdis) hy ⟨hc,hi⟩
  have hxI : x ∈ interior A := by
    rcases hsub hx with h | h
    · exact h
    · exact False.elim (interior_subset h hA)
  have hd : Disjoint (interior A) (interior Aᶜ) :=
    disjoint_left.mpr fun _ hy hz => interior_subset hz (interior_subset hy)
  exact interior_subset (isPreconnected_Ioo.subset_left_of_subset_union isOpen_interior
    isOpen_interior hd hsub ⟨x,hx,hxI⟩ hmid)

private theorem frontierRank_index_injective {α : Type*} {A : Set (α ⊕ Unit → ℝ)}
    {p : α → ℝ} {x : ℝ} {i j : ℕ}
    (hf : (frontier (scalarProjectionFiber A p)).Finite)
    (hi : Sum.elim p (fun _ => x) ∈ FrontierRank A i)
    (hj : Sum.elim p (fun _ => x) ∈ FrontierRank A j) :
    i = j :=
  ((frontierRank_realize hf i).mp hi).2.symm.trans ((frontierRank_realize hf j).mp hj).2

theorem ranked_fiber_partition {α : Type*} {A : Set (α ⊕ Unit → ℝ)}
    {p : α → ℝ} {N : ℕ} {B : ℝ}
    (hbound : scalarProjectionFiber A p ⊆ Icc (-B) B)
    (hf : (frontier (scalarProjectionFiber A p)).Finite)
    (hN : hf.toFinset.card ≤ N) (x : ℝ) :
    x ∈ scalarProjectionFiber A p ↔ ∃! label : Fin N × Bool,
      Sum.elim p (fun _ => x) ∈ RankedFiberCell A label.1.val label.2 := by
  obtain ⟨hc,_,_,hd⟩ := scalar_vertical_fiber_partition hbound hf
  constructor
  · intro hx
    rcases (hc x).mp hx with ⟨hA,hfr⟩ | ⟨l,r,hgap,hxr⟩
    · obtain ⟨n,hn⟩ := frontierRank_exists hf hN hfr
      refine ⟨(n,false),⟨hA,hn⟩,?_⟩
      rintro ⟨m,b⟩ hb
      cases b
      · exact Prod.ext (Fin.ext (frontierRank_index_injective hf hb.2 hn)) rfl
      · change x ∈ scalarProjectionFiber A p ∧ ∃ l r,
          Sum.elim p (fun _ => l) ∈ FrontierRank A m.val ∧
          r ∈ frontier (scalarProjectionFiber A p) ∧
          Disjoint (Ioo l r) (frontier (scalarProjectionFiber A p)) ∧ x ∈ Ioo l r at hb
        obtain ⟨_,l,r,_,_,hNo,hx'⟩ := hb
        exact False.elim ((disjoint_left.mp hNo) hx' hfr)
    · obtain ⟨n,hn⟩ := frontierRank_exists hf hN hgap.1
      refine ⟨(n,true),⟨hx,l,r,hn,hgap.2.1,hgap.2.2.2.1,hxr⟩,?_⟩
      rintro ⟨m,b⟩ hb
      cases b
      · exact False.elim ((disjoint_left.mp hgap.2.2.2.1) hxr
          ((frontierRank_realize hf m.val).mp hb.2).1)
      · change x ∈ scalarProjectionFiber A p ∧ ∃ l r,
          Sum.elim p (fun _ => l) ∈ FrontierRank A m.val ∧
          r ∈ frontier (scalarProjectionFiber A p) ∧
          Disjoint (Ioo l r) (frontier (scalarProjectionFiber A p)) ∧ x ∈ Ioo l r at hb
        obtain ⟨hA,l',r',hl',hr',hNo,hxr'⟩ := hb
        have hgap' := ranked_gap_occupied ((frontierRank_realize hf m.val).mp hl').1 hr' hNo hxr' hA
        rcases hd l r l' r' hgap hgap' with h | ⟨he,_⟩
        · exact False.elim ((disjoint_left.mp h) hxr hxr')
        · subst l'
          exact Prod.ext (Fin.ext (frontierRank_index_injective hf hl' hn)) rfl
  · rintro ⟨⟨n,b⟩,h,_⟩
    cases b <;> exact h.1

/-- Jointly semialgebraic, exhaustive, disjoint fibers with one finite label
set over all parameter values of the actual family. -/
theorem published_ranked_vertical_fiber_partition
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) {α : Type} [Finite α]
    (A : Set (α ⊕ Unit → ℝ)) (hA : HasPolynomialSignDescription A)
    (hbound : ∀ p : α → ℝ, ∃ B, scalarProjectionFiber A p ⊆ Icc (-B) B) :
    ∃ N : ℕ,
      (∀ i : Fin N × Bool, HasPolynomialSignDescription (RankedFiberCell A i.1.val i.2)) ∧
      ∀ p x, x ∈ scalarProjectionFiber A p ↔ ∃! label : Fin N × Bool,
        Sum.elim p (fun _ => x) ∈ RankedFiberCell A label.1.val label.2 := by
  classical
  obtain ⟨N,hN⟩ := published_scalar_fiber_frontier_card_bound hCell hHardt hQE A hA
  refine ⟨N,fun i => hQE.finite_sign_description _ (rankedFiberCell_definable (hasPolynomialSignDescription_definable hA)
    i.1.val i.2),?_⟩
  intro p x
  obtain ⟨B,hB⟩ := hbound p
  obtain ⟨hf,hcard⟩ := hN p
  letI := hf.fintype
  have hc : hf.toFinset.card ≤ N := by
    rwa [hf.card_toFinset, ← Nat.card_eq_fintype_card]
  exact ranked_fiber_partition hB hf hc x

end PaperI.CorridorBands
