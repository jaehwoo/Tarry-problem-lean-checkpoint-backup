import PaperILean.RankEntryBorelSelection

/-! An ordinal label for an actual simple root. It counts distinct smaller
roots in the literal axis polynomial. The witness relation may allow only
some of these roots. -/

noncomputable section
namespace PaperI.RankEntrySelection

open Set FirstOrder
open scoped Classical
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

variable {α β : Type}

theorem rootValues_finite_of_polynomial (A : Set ((α ⊕ β) → ℝ)) (r : β)
    (x : α → ℝ) (p : Polynomial ℝ) (hp : p ≠ 0)
    (hroot : ∀ w, Sum.elim x w ∈ A → p.eval (w r) = 0) :
    (rootValues A r x).Finite := by
  apply (p.roots.toFinset.finite_toSet).subset
  rintro z ⟨w, hw, rfl⟩
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (hroot w hw))

theorem firstOrderDomain_measurable [Finite α] [Finite β] {n : ℕ}
    (hQE : PublishedRealSemialgebraicity) (R : Fin n → Set ((α ⊕ β) → ℝ))
    (hR : ∀ m, (univ : Set ℝ).Definable Language.ring (R m)) (m : Fin n) :
    MeasurableSet (firstOrderDomain R m) := by
  simpa only [← BorelSpace.measurable_eq] using hasPolynomialSignDescription_borel
    (hQE.finite_sign_description _ (firstOrderDomain_definable R hR m))

def onAxis (Q : Set ((α ⊕ Unit) → ℝ)) (x : α → ℝ) (t : ℝ) : Prop :=
  Sum.elim x (fun _ => t) ∈ Q

def rootsBefore (Q : Set ((α ⊕ Unit) → ℝ)) (x : α → ℝ) (t : ℝ) : Set ℝ :=
  {s | onAxis Q x s ∧ s < t}

def rootOrdinal (Q : Set ((α ⊕ Unit) → ℝ)) (x : α → ℝ) (t : ℝ) (b : ℕ) : Prop :=
  ∃ w : Fin b → ℝ, Function.Injective w ∧
    ∀ y : ℝ, y ∈ rootsBefore Q x t ↔ ∃ i, w i = y

theorem rootOrdinal_of_polynomial (Q : Set ((α ⊕ Unit) → ℝ)) (x : α → ℝ) (t : ℝ)
    (p : Polynomial ℝ) (hp : p ≠ 0)
    (hroot : ∀ z, onAxis Q x z → p.eval z = 0) :
    ∃ b ≤ p.natDegree, rootOrdinal Q x t b := by
  let S := p.roots.toFinset.filter (fun z => onAxis Q x z ∧ z < t)
  have hS (y : ℝ) : y ∈ S ↔ y ∈ rootsBefore Q x t := by
    rw [Finset.mem_filter]
    constructor
    · exact And.right
    · intro hy
      exact ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (hroot y hy.1)), hy⟩
  let e : Fin S.card ≃ {y // y ∈ S} := (Finset.equivFin S).symm
  refine ⟨S.card, (Finset.card_filter_le _ _).trans
    (Multiset.toFinset_card_le _ |>.trans (Polynomial.card_roots' p)), fun i => (e i).val, ?_, ?_⟩
  · intro i j hij
    exact e.injective (Subtype.ext hij)
  · intro y
    constructor
    · intro hy
      let z : {y // y ∈ S} := ⟨y, (hS y).mpr hy⟩
      exact ⟨e.symm z, by simp [z]⟩
    · rintro ⟨i, rfl⟩
      exact (hS (e i).val).mp (e i).property

private theorem definable_fin_forall [Finite α] {b : ℕ}
    (p : Fin b → (α → ℝ) → Prop)
    (hp : ∀ i, (univ : Set ℝ).Definable Language.ring {z | p i z}) :
    (univ : Set ℝ).Definable Language.ring {z | ∀ i, p i z} := by
  convert definable_finset_biInter hp Finset.univ using 1
  ext z
  simp

private theorem definable_fin_exists [Finite α] {b : ℕ}
    (p : Fin b → (α → ℝ) → Prop)
    (hp : ∀ i, (univ : Set ℝ).Definable Language.ring {z | p i z}) :
    (univ : Set ℝ).Definable Language.ring {z | ∃ i, p i z} := by
  convert definable_finset_biUnion hp Finset.univ using 1
  ext z
  simp

private theorem coordinates_eq_definable [Finite α] (i j : α) :
    (univ : Set ℝ).Definable Language.ring {z : α → ℝ | z i = z j} := by
  convert (realPolynomial_le_definable (MvPolynomial.X i) (MvPolynomial.X j)).inter
    (realPolynomial_le_definable (MvPolynomial.X j) (MvPolynomial.X i)) using 1
  ext z
  simp only [mem_setOf_eq, mem_inter_iff, MvPolynomial.eval_X]
  exact le_antisymm_iff

private theorem coordinate_injective_definable [Finite α] {b : ℕ} (f : Fin b → α) :
    (univ : Set ℝ).Definable Language.ring {z : α → ℝ | Function.Injective (z ∘ f)} := by
  apply definable_fin_forall fun i z => ∀ j, z (f i) = z (f j) → i = j
  intro i
  apply definable_fin_forall
  intro j
  by_cases he : i = j
  · simp [he]
  · simpa [he, ne_eq] using (coordinates_eq_definable (f i) (f j)).compl

theorem rootOrdinal_definable [Finite α] (Q : Set ((α ⊕ Unit) → ℝ))
    (hQ : (univ : Set ℝ).Definable Language.ring Q) (b : ℕ) :
    (univ : Set ℝ).Definable Language.ring
      {z : (α ⊕ Unit) → ℝ | rootOrdinal Q (z ∘ Sum.inl) (z (Sum.inr ())) b} := by
  let γ := (α ⊕ Unit) ⊕ Fin b
  let κ := γ ⊕ Unit
  let label : Fin b → κ := Sum.inl ∘ Sum.inr
  let newRoot : κ := Sum.inr ()
  let chosen : κ := Sum.inl (Sum.inl (Sum.inr ()))
  let copy : α ⊕ Unit → κ :=
    Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) Sum.inr
  have hQ' : (univ : Set ℝ).Definable Language.ring
      {v : κ → ℝ | v ∘ copy ∈ Q} := hQ.preimage_comp copy
  have hLT : (univ : Set ℝ).Definable Language.ring
      {v : κ → ℝ | v newRoot < v chosen} := by
    simpa only [MvPolynomial.eval_X] using
      realPolynomial_lt_definable (MvPolynomial.X newRoot) (MvPolynomial.X chosen)
  let Before : Set (κ → ℝ) := {v | v ∘ copy ∈ Q ∧ v newRoot < v chosen}
  have hBefore : (univ : Set ℝ).Definable Language.ring Before := hQ'.inter hLT
  let Found : Set (κ → ℝ) := {v | ∃ i, v (label i) = v newRoot}
  have hFound : (univ : Set ℝ).Definable Language.ring Found :=
    definable_fin_exists _ (fun i => coordinates_eq_definable (label i) newRoot)
  have hIff : (univ : Set ℝ).Definable Language.ring
      {v : κ → ℝ | v ∈ Before ↔ v ∈ Found} := by
    convert (hBefore.inter hFound).union (hBefore.compl.inter hFound.compl) using 1
    ext v
    simp only [mem_setOf_eq, mem_inter_iff, mem_compl_iff, mem_union]
    tauto
  have hListed : (univ : Set ℝ).Definable Language.ring
      {z : γ → ℝ | ∀ w : Unit → ℝ, Sum.elim z w ∈ Before ↔ Sum.elim z w ∈ Found} :=
    realDefinable_forall hIff
  have hInj := coordinate_injective_definable (Sum.inr : Fin b → γ)
  convert realDefinable_exists (hInj.inter hListed) using 1
  ext z
  apply exists_congr
  intro w
  simp only [mem_setOf_eq, mem_inter_iff, Function.comp_def, Sum.elim_inr]
  apply and_congr_right'
  have hAt (y : ℝ) :
      (Sum.elim (Sum.elim z w) (fun _ => y) : κ → ℝ) ∘ copy =
        Sum.elim (z ∘ Sum.inl) (fun _ => y) := by
    funext i
    cases i <;> rfl
  have hUnfold (y : ℝ) :
      (Sum.elim (Sum.elim z w) (fun _ => y) ∈ Before ↔
        Sum.elim (Sum.elim z w) (fun _ => y) ∈ Found) ↔
      (y ∈ rootsBefore Q (z ∘ Sum.inl) (z (Sum.inr ())) ↔ ∃ i, w i = y) := by
    change (((Sum.elim (Sum.elim z w) (fun _ => y) : κ → ℝ) ∘ copy ∈ Q ∧
        y < z (Sum.inr ()) ↔ ∃ i : Fin b, w i = y) ↔
      (Sum.elim (z ∘ Sum.inl) (fun _ => y) ∈ Q ∧
        y < z (Sum.inr ()) ↔ ∃ i : Fin b, w i = y))
    rw [hAt]
  constructor
  · intro h y
    have he : y = fun _ => y () := by funext q; cases q; rfl
    rw [he]
    exact (hUnfold (y ())).mpr (h (y ()))
  · intro h y
    exact (hUnfold y).mp (h (fun _ => y))

theorem rootOrdinal_measurable [Finite α] (hQE : PublishedRealSemialgebraicity)
    (Q : Set ((α ⊕ Unit) → ℝ))
    (hQ : (univ : Set ℝ).Definable Language.ring Q) (b : ℕ) :
    MeasurableSet {z : (α ⊕ Unit) → ℝ | rootOrdinal Q (z ∘ Sum.inl) (z (Sum.inr ())) b} := by
  simpa only [← BorelSpace.measurable_eq] using hasPolynomialSignDescription_borel
    (hQE.finite_sign_description _ (rootOrdinal_definable Q hQ b))

private def rootOrdinal_equiv {Q : Set ((α ⊕ Unit) → ℝ)} {x : α → ℝ} {t : ℝ}
    {b : ℕ} (h : rootOrdinal Q x t b) : Fin b ≃ rootsBefore Q x t := by
  classical
  let w := Classical.choose h
  have hw := Classical.choose_spec h
  let f (i : Fin b) : rootsBefore Q x t := ⟨w i, (hw.2 _).mpr ⟨i, rfl⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j hij
    exact hw.1 (congrArg Subtype.val hij)
  · intro y
    obtain ⟨i, hi⟩ := (hw.2 y.val).mp y.property
    exact ⟨i, Subtype.ext hi⟩

theorem rootOrdinal_unique {Q : Set ((α ⊕ Unit) → ℝ)} {x : α → ℝ} {t : ℝ}
    {b c : ℕ} (hb : rootOrdinal Q x t b) (hc : rootOrdinal Q x t c) : b = c := by
  simpa using Fintype.card_congr ((rootOrdinal_equiv hb).trans (rootOrdinal_equiv hc).symm)

theorem selectedRootOrdinal_measurable [Finite α] (hQE : PublishedRealSemialgebraicity)
    (Q : Set ((α ⊕ Unit) → ℝ))
    (hQ : (univ : Set ℝ).Definable Language.ring Q) {S : Set (α → ℝ)}
    {select : S → β → ℝ} (hsel : Measurable select) (r : β) (b : ℕ) :
    MeasurableSet {x : S | rootOrdinal Q x.val (select x r) b} := by
  let map : S → (α ⊕ Unit → ℝ) := fun x => Sum.elim x.val (fun _ => select x r)
  have hm : Measurable map := by
    apply measurable_pi_lambda
    intro i
    cases i with
    | inl a => exact (measurable_pi_apply a).comp measurable_subtype_coe
    | inr u => exact (measurable_pi_apply r).comp hsel
  exact hm (rootOrdinal_measurable hQE Q hQ b)

end PaperI.RankEntrySelection
