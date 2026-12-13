import PaperILean.ScalarSemialgebraicFrontier108
import Mathlib.Topology.Connected.LocallyConnected

open Set

namespace PaperI.CorridorBands

private theorem interval_inside_or_outside {A : Set ℝ} {l r : ℝ}
    (hfree : Disjoint (Ioo l r) (frontier A)) :
    Ioo l r ⊆ A ∨ Disjoint (Ioo l r) A := by
  have hu : IsOpen (interior A) := isOpen_interior
  have hv : IsOpen (interior Aᶜ) := isOpen_interior
  have hd : Disjoint (interior A) (interior Aᶜ) :=
    disjoint_left.mpr fun _ hx hy => interior_subset hy (interior_subset hx)
  have hsub : Ioo l r ⊆ interior A ∪ interior Aᶜ := by
    intro x hx
    by_cases hi : x ∈ interior A
    · exact Or.inl hi
    · apply Or.inr
      rw [interior_compl]
      exact fun hc => (disjoint_left.mp hfree) hx ⟨hc,hi⟩
  by_cases he : (Ioo l r ∩ interior A).Nonempty
  · exact Or.inl ((isPreconnected_Ioo.subset_left_of_subset_union hu hv hd hsub he).trans
      interior_subset)
  · refine Or.inr (disjoint_left.mpr ?_)
    intro x hx hA
    rcases hsub hx with h | h
    · exact he ⟨x,hx,h⟩
    · exact interior_subset h hA

/-- The actual gaps between consecutive frontier points of a bounded scalar
fiber. The midpoint tests occupancy of the whole open gap. -/
def OccupiedGap (A : Set ℝ) (l r : ℝ) : Prop :=
  l ∈ frontier A ∧ r ∈ frontier A ∧ l < r ∧
    Disjoint (Ioo l r) (frontier A) ∧ (l+r)/2 ∈ A

theorem OccupiedGap.subset {A : Set ℝ} {l r : ℝ}
    (h : OccupiedGap A l r) : Ioo l r ⊆ A := by
  obtain ⟨_,_,hlr,hdis,hmid⟩ := h
  rcases interval_inside_or_outside hdis with hsub | hbad
  · exact hsub
  · exact False.elim ((disjoint_left.mp hbad) (show (l+r)/2 ∈ Ioo l r from
      ⟨by linarith,by linarith⟩) hmid)

private theorem open_gap_unique {A : Set ℝ} {l r l' r' x : ℝ}
    (h : OccupiedGap A l r) (h' : OccupiedGap A l' r')
    (hx : x ∈ Ioo l r) (hx' : x ∈ Ioo l' r') :
    l = l' ∧ r = r' := by
  obtain ⟨hl,hr,_,hd,_⟩ := h
  obtain ⟨hl',hr',_,hd',_⟩ := h'
  constructor
  · rcases lt_trichotomy l l' with ht | ht | ht
    · exact False.elim ((disjoint_left.mp hd) ⟨ht,hx'.1.trans hx.2⟩ hl')
    · exact ht
    · exact False.elim ((disjoint_left.mp hd') ⟨ht,hx.1.trans hx'.2⟩ hl)
  · rcases lt_trichotomy r r' with ht | ht | ht
    · exact False.elim ((disjoint_left.mp hd') ⟨hx'.1.trans hx.2,ht⟩ hr)
    · exact ht
    · exact False.elim ((disjoint_left.mp hd) ⟨hx.1.trans hx'.2,ht⟩ hr')

private theorem bounded_fiber_frontiers_exist {A : Set ℝ} {B x : ℝ}
    (hA : A ⊆ Icc (-B) B) (hx : x ∈ A) :
    (∃ y ∈ frontier A, y ≤ x) ∧ (∃ y ∈ frontier A, x ≤ y) := by
  have hnon : A.Nonempty := ⟨x,hx⟩
  have hlo : BddBelow A := ⟨-B,fun y hy => (hA hy).1⟩
  have hhi : BddAbove A := ⟨B,fun y hy => (hA hy).2⟩
  have hinf : sInf A ∈ closure A := csInf_mem_closure hnon hlo
  have hsup : sSup A ∈ closure A := csSup_mem_closure hnon hhi
  have hinf' : sInf A ∉ interior A := by
    intro h
    obtain ⟨l,r,hlr,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (isOpen_interior.mem_nhds h)
    obtain ⟨y,hyl,hy⟩ := exists_between hlr.1
    exact (not_le_of_gt hy) (csInf_le hlo (interior_subset (hsub ⟨hyl,hy.trans hlr.2⟩)))
  have hsup' : sSup A ∉ interior A := by
    intro h
    obtain ⟨l,r,hlr,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (isOpen_interior.mem_nhds h)
    obtain ⟨y,hy,hyr⟩ := exists_between hlr.2
    exact (not_le_of_gt hy) (le_csSup hhi (interior_subset (hsub ⟨hlr.1.trans hy,hyr⟩)))
  exact ⟨⟨sInf A,⟨hinf,hinf'⟩,csInf_le hlo hx⟩,⟨sSup A,⟨hsup,hsup'⟩,le_csSup hhi hx⟩⟩

private theorem occupied_gap_of_mem_not_frontier {A : Set ℝ} {B x : ℝ}
    (hA : A ⊆ Icc (-B) B) (hfinite : (frontier A).Finite)
    (hx : x ∈ A) (hxf : x ∉ frontier A) :
    ∃ l r, OccupiedGap A l r ∧ x ∈ Ioo l r := by
  classical
  obtain ⟨⟨a,ha,hax⟩,⟨b,hb,hxb⟩⟩ := bounded_fiber_frontiers_exist hA hx
  let F := hfinite.toFinset
  let L := F.filter (· < x)
  let R := F.filter (x < ·)
  have hL : L.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨hfinite.mem_toFinset.mpr ha,
    lt_of_le_of_ne hax (fun h => hxf (h ▸ ha))⟩⟩
  have hR : R.Nonempty := ⟨b,Finset.mem_filter.mpr ⟨hfinite.mem_toFinset.mpr hb,
    lt_of_le_of_ne hxb (fun h => hxf (h.symm ▸ hb))⟩⟩
  let l := L.max' hL
  let r := R.min' hR
  obtain ⟨hlF,hlx⟩ := Finset.mem_filter.mp (L.max'_mem hL)
  obtain ⟨hrF,hxr⟩ := Finset.mem_filter.mp (R.min'_mem hR)
  have hdis : Disjoint (Ioo l r) (frontier A) := by
    apply disjoint_left.mpr
    intro y hy hF
    rcases lt_trichotomy y x with hyx | h | hxy
    · exact (not_le_of_gt hy.1) (L.le_max' y (Finset.mem_filter.mpr ⟨hfinite.mem_toFinset.mpr hF,hyx⟩))
    · exact hxf (h ▸ hF)
    · exact (not_le_of_gt hy.2) (R.min'_le y (Finset.mem_filter.mpr ⟨hfinite.mem_toFinset.mpr hF,hxy⟩))
  have hsub : Ioo l r ⊆ A := by
    rcases interval_inside_or_outside hdis with h | h
    · exact h
    · exact False.elim ((disjoint_left.mp h) ⟨hlx,hxr⟩ hx)
  have hlr := hlx.trans hxr
  exact ⟨l,r,⟨hfinite.mem_toFinset.mp hlF,hfinite.mem_toFinset.mp hrF,hlr,hdis,
    hsub ⟨by linarith,by linarith⟩⟩,⟨hlx,hxr⟩⟩

/-- A bounded scalar fiber has an exhaustive disjoint decomposition into
its included frontier points and occupied gaps. The same construction
applies to arbitrary mixes of open, closed, and isolated fibers. -/
theorem scalar_vertical_fiber_partition {A : Set ℝ} {B : ℝ}
    (hA : A ⊆ Icc (-B) B) (hfinite : (frontier A).Finite) :
    (∀ x : ℝ, x ∈ A ↔ (x ∈ A ∧ x ∈ frontier A) ∨
      ∃ l r, OccupiedGap A l r ∧ x ∈ Ioo l r) ∧
    (∀ l r, OccupiedGap A l r → Ioo l r ⊆ A) ∧
    (∀ l r, OccupiedGap A l r → Disjoint (Ioo l r) (A ∩ frontier A)) ∧
    (∀ l r l' r', OccupiedGap A l r → OccupiedGap A l' r' →
      Disjoint (Ioo l r) (Ioo l' r') ∨ (l = l' ∧ r = r')) := by
  refine ⟨?_,fun _ _ h => h.subset,?_,?_⟩
  · intro x
    constructor
    · intro hx
      by_cases hxf : x ∈ frontier A
      · exact Or.inl ⟨hx,hxf⟩
      · exact Or.inr (occupied_gap_of_mem_not_frontier hA hfinite hx hxf)
    · rintro (⟨hx,_⟩ | ⟨l,r,h,hx⟩)
      · exact hx
      · exact h.subset hx
  · intro l r h
    exact h.2.2.2.1.mono_right inter_subset_right
  · intro l r l' r' h h'
    by_cases he : (l = l' ∧ r = r')
    · exact Or.inr he
    · exact Or.inl (disjoint_left.mpr fun _ hx hx' => he (open_gap_unique h h' hx hx'))

end PaperI.CorridorBands
