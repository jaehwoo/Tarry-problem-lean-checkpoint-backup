import PaperILean.OriginalFullParentCoreRootSelection
import PaperILean.RankEntryModelShift

/-! First-order selection on the exact root/frame/comparator witness relation.
The first eligible order and the least eligible real root are fixed before
invoking the Borel selector for the remaining tied witness coordinates. -/

noncomputable section
namespace PaperI.RankEntrySelection

open Set FirstOrder
open scoped Classical
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

variable {α β : Type} {n : ℕ}

def earlierOrderDomain (R : Fin n → Set ((α ⊕ β) → ℝ)) (m : Fin n) : Set (α → ℝ) :=
  ⋃ j ∈ Finset.univ.filter (fun j => j < m), projectionDomain (R j)

def firstOrderDomain (R : Fin n → Set ((α ⊕ β) → ℝ)) (m : Fin n) : Set (α → ℝ) :=
  projectionDomain (R m) \ earlierOrderDomain R m

theorem firstOrderDomain_mem_iff {R : Fin n → Set ((α ⊕ β) → ℝ)}
    {x : α → ℝ} {m : Fin n} :
    x ∈ firstOrderDomain R m ↔
      x ∈ projectionDomain (R m) ∧ ∀ j < m, x ∉ projectionDomain (R j) := by
  simp [firstOrderDomain, earlierOrderDomain]

theorem firstOrderDomain_partition (R : Fin n → Set ((α ⊕ β) → ℝ)) :
    Pairwise (fun m j => Disjoint (firstOrderDomain R m) (firstOrderDomain R j)) ∧
    (⋃ m, firstOrderDomain R m) = ⋃ m, projectionDomain (R m) := by
  constructor
  · intro m j hmj
    apply disjoint_left.mpr
    intro x hx hy
    have hx' := firstOrderDomain_mem_iff.mp hx
    have hy' := firstOrderDomain_mem_iff.mp hy
    rcases lt_or_gt_of_ne hmj with h | h
    · exact hy'.2 m h hx'.1
    · exact hx'.2 j h hy'.1
  · ext x
    constructor
    · intro hx
      obtain ⟨m, hm⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨m, (firstOrderDomain_mem_iff.mp hm).1⟩
    · intro hx
      obtain ⟨m, hm⟩ := mem_iUnion.mp hx
      let good := Finset.univ.filter (fun j => x ∈ projectionDomain (R j))
      have hgood : good.Nonempty := ⟨m, by simp [good, hm]⟩
      let j := good.min' hgood
      have hj : j ∈ good := Finset.min'_mem _ _
      refine mem_iUnion.mpr ⟨j, firstOrderDomain_mem_iff.mpr ⟨(Finset.mem_filter.mp hj).2, ?_⟩⟩
      intro i hi hxi
      have hmem : i ∈ good := by simp [good, hxi]
      exact (not_le_of_gt hi) (Finset.min'_le _ _ hmem)

def rootValues (A : Set ((α ⊕ β) → ℝ)) (r : β) (x : α → ℝ) : Set ℝ :=
  (fun w : β → ℝ => w r) '' projectionFiber A x

def leastRootWitness (A : Set ((α ⊕ β) → ℝ)) (r : β) : Set ((α ⊕ β) → ℝ) :=
  A ∩ {z | ∀ w : β → ℝ, Sum.elim (z ∘ Sum.inl) w ∈ A → z (Sum.inr r) ≤ w r}

theorem leastRootWitness_domain (A : Set ((α ⊕ β) → ℝ)) (r : β)
    (hfinite : ∀ x, (rootValues A r x).Finite) :
    projectionDomain (leastRootWitness A r) = projectionDomain A := by
  ext x
  constructor
  · rintro ⟨w, hw, _⟩
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    have hx : (rootValues A r x).Nonempty := ⟨w r, w, hw, rfl⟩
    obtain ⟨u, hu, hmin⟩ := Set.Finite.exists_minimal_wrt id _ (hfinite x) hx
    obtain ⟨v, hv, hvu⟩ := hu
    refine ⟨v, hv, ?_⟩
    intro w' hw'
    have hxx : (Sum.elim x v ∘ Sum.inl) = x := rfl
    rw [hxx] at hw'
    change v r ≤ w' r
    change v r = u at hvu
    simp only [id_eq] at hmin
    by_contra! hneg
    have heq : u = w' r := hmin _ ⟨w', hw', rfl⟩ (by linarith)
    linarith

theorem leastRootWitness_definable [Finite α] [Finite β]
    (A : Set ((α ⊕ β) → ℝ)) (r : β)
    (hA : (univ : Set ℝ).Definable Language.ring A) :
    (univ : Set ℝ).Definable Language.ring (leastRootWitness A r) := by
  let copy : α ⊕ β → (α ⊕ β) ⊕ β :=
    Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  have hExtract :
      (univ : Set ℝ).Definable Language.ring
        {w : ((α ⊕ β) ⊕ β) → ℝ | w ∘ copy ∈ A} :=
    hA.preimage_comp copy
  have hLe := realPolynomial_le_definable
    (MvPolynomial.X (Sum.inl (Sum.inr r) : (α ⊕ β) ⊕ β))
    (MvPolynomial.X (Sum.inr r))
  refine hA.inter ?_
  convert realDefinable_forall (hExtract.compl.union hLe) using 1
  ext z
  apply forall_congr'
  intro w
  have hCopy : Sum.elim z w ∘ copy = Sum.elim (z ∘ Sum.inl) w := by
    funext j
    cases j <;> rfl
  simp only [mem_setOf_eq, mem_union, mem_compl_iff, hCopy, MvPolynomial.eval_X, Sum.elim_inl,
    Sum.elim_inr, or_iff_not_imp_left, not_not]

theorem firstOrderDomain_definable [Finite α] [Finite β]
    (R : Fin n → Set ((α ⊕ β) → ℝ))
    (hR : ∀ m, (univ : Set ℝ).Definable Language.ring (R m)) (m : Fin n) :
    (univ : Set ℝ).Definable Language.ring (firstOrderDomain R m) := by
  have hD (j : Fin n) : (univ : Set ℝ).Definable Language.ring (projectionDomain (R j)) :=
    realDefinable_exists (hR j)
  exact (hD m).inter (definable_finset_biUnion hD _).compl

theorem first_order_least_root_borel [Finite α] [Finite β]
    (hQE : PublishedRealSemialgebraicity) (hHardt : PublishedSemialgebraicHardtTriviality)
    (R : Fin n → Set ((α ⊕ β) → ℝ)) (r : β)
    (hR : ∀ m, (univ : Set ℝ).Definable Language.ring (R m))
    (hfinite : ∀ m x, (rootValues (R m) r x).Finite) (m : Fin n) :
    ∃ select : firstOrderDomain R m → (β → ℝ), Measurable select ∧
      ∀ x, Sum.elim x.val (select x) ∈ R m ∧
        (∀ j < m, x.val ∉ projectionDomain (R j)) ∧
        (∀ w, Sum.elim x.val w ∈ R m → select x r ≤ w r) := by
  let A := leastRootWitness (R m) r
  have hA := leastRootWitness_definable (R m) r (hR m)
  obtain ⟨select, hMeas, hSelect⟩ :=
    published_semialgebraic_borel_selection hQE hHardt A (hQE.finite_sign_description A hA)
  have hInc (x : firstOrderDomain R m) : x.val ∈ projectionDomain A := by
    change x.val ∈ projectionDomain (leastRootWitness (R m) r)
    rw [leastRootWitness_domain _ _ (hfinite m)]
    exact (firstOrderDomain_mem_iff.mp x.property).1
  let inc : firstOrderDomain R m → projectionDomain A := fun x => ⟨x.val, hInc x⟩
  have hIncMeas : Measurable inc := measurable_subtype_coe.subtype_mk
  refine ⟨select ∘ inc, hMeas.comp hIncMeas, fun x => ?_⟩
  have hx := hSelect (inc x)
  change Sum.elim x.val (select (inc x)) ∈ leastRootWitness (R m) r at hx
  exact ⟨hx.1, (firstOrderDomain_mem_iff.mp x.property).2, hx.2⟩

theorem firstRoot_normalFrame_measurable {X : Type*} [MeasurableSpace X]
    {select : X → β → ℝ} (hselect : Measurable select) (r a b : β) :
    Measurable (fun x => RankEntryModelShift.normalFrame (select x r) (select x a) (select x b)) := by
  apply measurable_pi_lambda
  intro i
  fin_cases i <;> simp [RankEntryModelShift.normalFrame] <;>
    exact (measurable_pi_apply _).comp hselect

theorem indexed_normalFrame_measurable {X J : Type*} [MeasurableSpace X] [MeasurableSpace J]
    (j : J) (weight : J → ℝ) {select : X → β → ℝ} (hselect : Measurable select) (r a b : β) :
    Measurable (fun x => ((j, weight j),
      RankEntryModelShift.normalFrame (select x r) (select x a) (select x b))) :=
  measurable_const.prodMk (firstRoot_normalFrame_measurable hselect r a b)

end PaperI.RankEntrySelection
