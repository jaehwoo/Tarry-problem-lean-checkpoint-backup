import PaperILean.CorridorBandCuts

/-! Each actual occupied vertical slot has a joint analytic good base and
the exact readouts needed to cut by signs and dyadic bands. -/

namespace PaperI.CorridorBands

open Set FirstOrder Filter
open scoped Topology
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {α : Type*} (S : Set (α → ℝ)) := (univ : Set ℝ).Definable Language.ring S

private theorem uniqueGraph_spec_at {α : Type*} (G : Set ((α ⊕ Unit) → ℝ))
    {p : α → ℝ} (hp : p ∈ uniqueGraphDomain G) (y : ℝ) :
    Sum.elim p (fun _ => y) ∈ G ↔ y = uniqueGraphValue G p := by
  have hs := Classical.choose_spec hp
  have hp' := uniqueGraphValue_eq G p ((Classical.choose hp) ()) hs
  exact (hs (fun _ => y)).trans ⟨fun he => he.trans hp'.2.symm,fun he => he.trans hp'.2⟩

private theorem endpoint_domain_iff {α : Type*} {A : Set (α ⊕ Unit → ℝ)}
    {p : α → ℝ} {n : ℕ} {gap upper : Bool}
    (hfinite : (frontier (scalarProjectionFiber A p)).Finite) :
    p ∈ uniqueGraphDomain (scalarEndpointRelation (RankedFiberCell A n gap) upper) ↔
      (scalarProjectionFiber (RankedFiberCell A n gap) p).Nonempty := by
  constructor
  · intro hp
    by_contra h
    have he := Set.not_nonempty_iff_eq_empty.mp h
    have hh := (uniqueGraph_spec_at _ hp _).mpr rfl
    have hc : uniqueGraphValue (scalarEndpointRelation (RankedFiberCell A n gap) upper) p ∈
        closure (scalarProjectionFiber (RankedFiberCell A n gap) p) := hh.1
    rwa [he,closure_empty] at hc
  · intro h
    obtain ⟨y,hy⟩ := rankedFiberCell_endpoint_graph hfinite h upper
    exact (uniqueGraphValue_eq _ p y hy).1

theorem rankedFiberCell_endpoint_value_shape {α : Type*} {A : Set (α ⊕ Unit → ℝ)}
    {p : α → ℝ} {n : ℕ} {gap : Bool}
    (hfinite : (frontier (scalarProjectionFiber A p)).Finite)
    (hne : (scalarProjectionFiber (RankedFiberCell A n gap) p).Nonempty) :
    let S := RankedFiberCell A n gap
    let l := uniqueGraphValue (scalarEndpointRelation S false) p
    let r := uniqueGraphValue (scalarEndpointRelation S true) p
    if gap then l < r ∧ scalarProjectionFiber S p = Ioo l r
    else l = r ∧ scalarProjectionFiber S p = {l} := by
  let S := RankedFiberCell A n gap
  let l := uniqueGraphValue (scalarEndpointRelation S false) p
  let r := uniqueGraphValue (scalarEndpointRelation S true) p
  change if gap then l < r ∧ scalarProjectionFiber S p = Ioo l r
    else l = r ∧ scalarProjectionFiber S p = {l}
  have hL := endpoint_domain_iff (upper := false) hfinite |>.mpr hne
  have hR := endpoint_domain_iff (upper := true) hfinite |>.mpr hne
  have hshape := rankedFiberCell_actual_shape hfinite hne
  cases gap
  · obtain ⟨y,hy⟩ := hshape
    have hc : closure (scalarProjectionFiber S p) = Icc y y := by
      rw [hy,closure_singleton,Icc_self]
    have hl : l = y := (scalarEndpointRelation_realize S p false hc le_rfl).mp
      ((uniqueGraph_spec_at _ hL _).mpr rfl)
    have hr : r = y := (scalarEndpointRelation_realize S p true hc le_rfl).mp
      ((uniqueGraph_spec_at _ hR _).mpr rfl)
    exact ⟨hl.trans hr.symm,by rw [hl,hy]⟩
  · obtain ⟨x,y,hxy,he⟩ := hshape
    have hc : closure (scalarProjectionFiber S p) = Icc x y := by rw [he,closure_Ioo hxy.ne]
    have hl : l = x := (scalarEndpointRelation_realize S p false hc hxy.le).mp
      ((uniqueGraph_spec_at _ hL _).mpr rfl)
    have hr : r = y := (scalarEndpointRelation_realize S p true hc hxy.le).mp
      ((uniqueGraph_spec_at _ hR _).mpr rfl)
    exact ⟨by rw [hl,hr]; exact hxy,by rw [hl,hr,he]⟩

structure SlotProfile (α : Type) [Fintype α]
    (S : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)) where
  B : Set ((α ⊕ Unit) → ℝ)
  regular : Set ((α ⊕ Unit) → ℝ)
  b_def : RD B
  regular_def : RD regular
  domain : ∀ p z, z ∈ scalarProjectionFiber B p ↔
    (scalarProjectionFiber S (Sum.elim p (fun _ => z))).Nonempty
  subset : regular ⊆ B
  open_fiber : ∀ p, IsOpen (scalarProjectionFiber regular p)
  exceptional : ∀ p, (scalarProjectionFiber (B \ regular) p).Finite
  left_analytic : ∀ p, AnalyticOnNhd ℝ (fun z => uniqueGraphValue (scalarEndpointRelation S false)
    (Sum.elim p (fun _ => z))) (scalarProjectionFiber regular p)
  right_analytic : ∀ p, AnalyticOnNhd ℝ (fun z => uniqueGraphValue (scalarEndpointRelation S true)
    (Sum.elim p (fun _ => z))) (scalarProjectionFiber regular p)

def SlotProfile.left {α : Type} [Fintype α] {S : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)}
    (_ : SlotProfile α S) (p : α → ℝ) (z : ℝ) : ℝ :=
  uniqueGraphValue (scalarEndpointRelation S false) (Sum.elim p (fun _ => z))

def SlotProfile.right {α : Type} [Fintype α] {S : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)}
    (_ : SlotProfile α S) (p : α → ℝ) (z : ℝ) : ℝ :=
  uniqueGraphValue (scalarEndpointRelation S true) (Sum.elim p (fun _ => z))

theorem published_ranked_slot_profile (hCell : PublishedFiniteConnectedCover)
    (hQE : PublishedRealSemialgebraicity) (hNash : PublishedPiecewiseNashExtensions)
    {α : Type} [Fintype α] {A : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)}
    (hA : HasPolynomialSignDescription A) (n : ℕ) (gap : Bool) :
    Nonempty (SlotProfile α (RankedFiberCell A n gap)) := by
  classical
  let S := RankedFiberCell A n gap
  have hS : RD S := rankedFiberCell_definable (hasPolynomialSignDescription_definable hA) n gap
  obtain ⟨L,hLd,hLsub,hL⟩ := published_endpoint_regular_locus hNash hCell hQE hS false
  obtain ⟨R,hRd,hRsub,hR⟩ := published_endpoint_regular_locus hNash hCell hQE hS true
  let B : Set ((α ⊕ Unit) → ℝ) := {v | (scalarProjectionFiber S v).Nonempty}
  have hd (p : (α ⊕ Unit) → ℝ) (upper : Bool) :
      p ∈ uniqueGraphDomain (scalarEndpointRelation S upper) ↔ p ∈ B := by
    exact endpoint_domain_iff (published_scalar_fiber_frontier_finite hCell A hA p)
  refine ⟨⟨B,L ∩ R,scalarDomain_definable hS,hLd.inter hRd,fun p z => Iff.rfl,?_,?_,?_,?_,?_⟩⟩
  · exact fun p hp => (hd p false).mp (hLsub hp.1)
  · intro p
    exact (hL p).1.inter (hR p).1
  · intro p
    apply (((hL p).2.2).union (hR p).2.2).subset
    intro z hz
    have hB : Sum.elim p (fun _ => z) ∈ B := hz.1
    have hBad : ¬ (Sum.elim p (fun _ => z) ∈ L ∧ Sum.elim p (fun _ => z) ∈ R) := hz.2
    by_cases hl : Sum.elim p (fun _ => z) ∈ L
    · exact Or.inr ⟨(hd _ true).mpr hB,fun hr => hBad ⟨hl,hr⟩⟩
    · exact Or.inl ⟨(hd _ false).mpr hB,hl⟩
  · exact fun p => (hL p).2.1.mono fun _ h => h.1
  · exact fun p => (hR p).2.1.mono fun _ h => h.2

def slotScalarGraph {α : Type*} (S : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)) (i : Fin 4) :
    Set (((α ⊕ Unit) ⊕ Unit) → ℝ) :=
  ![scalarEndpointRelation S false,scalarEndpointRelation S true,
    endpointMeanDiffGraph (scalarEndpointRelation S false) (scalarEndpointRelation S true) false,
    endpointMeanDiffGraph (scalarEndpointRelation S false) (scalarEndpointRelation S true) true] i

def slotScalarFunction {α : Type} [Fintype α] {S : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)}
    (F : SlotProfile α S) (p : α → ℝ) (i : Fin 4) : ℝ → ℝ :=
  ![F.left p,F.right p,corridorMid (F.left p) (F.right p),corridorWidth (F.left p) (F.right p)] i

theorem slotScalarGraph_definable {α : Type} [Fintype α]
    {S : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)} (hS : RD S) (i : Fin 4) : RD (slotScalarGraph S i) := by
  have hl := scalarEndpointRelation_definable hS false
  have hr := scalarEndpointRelation_definable hS true
  fin_cases i
  · exact hl
  · exact hr
  · exact endpointMeanDiffGraph_definable hl hr false
  · exact endpointMeanDiffGraph_definable hl hr true

theorem slotScalarGraph_realize {α : Type} [Fintype α]
    {A : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)} (hCell : PublishedFiniteConnectedCover)
    (hA : HasPolynomialSignDescription A) {n : ℕ} {gap : Bool}
    (F : SlotProfile α (RankedFiberCell A n gap)) (p : α → ℝ) {z : ℝ}
    (hz : z ∈ scalarProjectionFiber F.B p) (i : Fin 4) (y : ℝ) :
    Sum.elim (Sum.elim p (fun _ => z)) (fun _ => y) ∈ slotScalarGraph (RankedFiberCell A n gap) i ↔
      y = slotScalarFunction F p i z := by
  have hne := (F.domain p z).mp hz
  have hf := published_scalar_fiber_frontier_finite hCell A hA (Sum.elim p (fun _ => z))
  have hl := (endpoint_domain_iff (upper := false) hf).mpr hne
  have hr := (endpoint_domain_iff (upper := true) hf).mpr hne
  have hL (x : ℝ) : Sum.elim (Sum.elim p (fun _ => z)) (fun _ => x) ∈
      scalarEndpointRelation (RankedFiberCell A n gap) false ↔ x = F.left p z :=
    uniqueGraph_spec_at _ hl x
  have hR (x : ℝ) : Sum.elim (Sum.elim p (fun _ => z)) (fun _ => x) ∈
      scalarEndpointRelation (RankedFiberCell A n gap) true ↔ x = F.right p z :=
    uniqueGraph_spec_at _ hr x
  fin_cases i
  · exact hL y
  · exact hR y
  · simpa only [slotScalarGraph,slotScalarFunction,corridorMid,Matrix.cons_val,Fin.zero_eta,
      Bool.false_eq_true,if_false,add_comm] using endpointMeanDiffGraph_realize _ _ _ false hL hR y
  · simpa only [slotScalarGraph,slotScalarFunction,corridorWidth,Matrix.cons_val,Fin.zero_eta,
      if_true,sub_eq_add_neg] using endpointMeanDiffGraph_realize _ _ _ true hL hR y

theorem slotScalarFunction_analytic {α : Type} [Fintype α]
    {S : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)} (F : SlotProfile α S) (p : α → ℝ) (i : Fin 4) :
    AnalyticOnNhd ℝ (slotScalarFunction F p i) (scalarProjectionFiber F.regular p) := by
  intro z hz
  fin_cases i
  · exact F.left_analytic p z hz
  · exact F.right_analytic p z hz
  · simpa only [slotScalarFunction,corridorMid,Matrix.cons_val,Fin.zero_eta,div_eq_mul_inv] using
      ((F.left_analytic p z hz).add (F.right_analytic p z hz)).mul
        (analyticAt_const (v := (2 : ℝ)⁻¹))
  · simpa only [slotScalarFunction,corridorWidth,Matrix.cons_val,Fin.zero_eta,div_eq_mul_inv] using
      ((F.right_analytic p z hz).sub (F.left_analytic p z hz)).mul
        (analyticAt_const (v := (2 : ℝ)⁻¹))

theorem slotScalarGraph_local {α : Type} [Fintype α]
    {A : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)} (hCell : PublishedFiniteConnectedCover)
    (hA : HasPolynomialSignDescription A) {n : ℕ} {gap : Bool}
    (F : SlotProfile α (RankedFiberCell A n gap)) (p : α → ℝ) {z : ℝ}
    (hz : z ∈ scalarProjectionFiber F.regular p) (i : Fin 4) :
    ∀ᶠ t in 𝓝 z, ∀ y : ℝ,
      Sum.elim p ![t,y] ∈ asScalarGraph (slotScalarGraph (RankedFiberCell A n gap) i) ↔
        y = slotScalarFunction F p i t := by
  filter_upwards [(F.open_fiber p).mem_nhds hz] with t ht
  intro y
  exact slotScalarGraph_realize hCell hA F p (F.subset ht) i y

end

end PaperI.CorridorBands
