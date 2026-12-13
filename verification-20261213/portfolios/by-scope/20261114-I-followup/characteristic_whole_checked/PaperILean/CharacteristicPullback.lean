import PaperILean.CharacteristicUniformCells

noncomputable section

namespace PaperI.Characteristic

open Set FirstOrder BoundedCharacteristic
open scoped Topology
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- A finite collection of finite truth frontiers can be accumulated into a
single cut set. Individual sets can have arbitrary values at a cut time. -/
theorem combine_truth_cuts {ι : Type} [Fintype ι] (S : ι → Set ℝ) (K : ι → ℕ)
    {a b : ℝ}
    (h : ∀ i, ∃ C : Finset ℝ, C.card ≤ K i ∧ frontier (S i) ⊆ C) :
    ∃ C : Finset ℝ, a ∈ C ∧ b ∈ C ∧ C.card ≤ 2 + ∑ i, K i ∧
      ∀ i, frontier (S i) ⊆ C := by
  classical
  choose E hE hF using h
  let U := Finset.univ.biUnion E
  let C := {a,b} ∪ U
  refine ⟨C,by simp [C],by simp [C],?_,?_⟩
  · apply (Finset.card_union_le _ _).trans
    apply add_le_add Finset.card_le_two
    exact (Finset.card_biUnion_le : U.card ≤ ∑ i, (E i).card).trans
      (Finset.sum_le_sum fun i _ => hE i)
  · intro i t ht
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hF i ht⟩)

theorem frontier_outside_endpoints_of_restrict_interior {S I : Set ℝ} {a b : ℝ}
    (hI : I ⊆ Icc a b)
    (hS : S ⊆ I) {C : Finset ℝ} (ha : a ∈ C) (hb : b ∈ C)
    (hF : frontier (S ∩ Ioo a b) ⊆ C) : frontier S ⊆ C := by
  intro t ht
  have hm : t ∈ Icc a b := by
    have h := closure_mono (hS.trans hI) ht.1
    simpa only [isClosed_Icc.closure_eq] using h
  by_cases hta : t = a
  · simpa only [hta] using ha
  by_cases htb : t = b
  · simpa only [htb] using hb
  have htI : t ∈ Ioo a b := ⟨lt_of_le_of_ne hm.1 (Ne.symm hta), lt_of_le_of_ne hm.2 htb⟩
  apply hF
  refine ⟨?_,?_⟩
  · rw [mem_closure_iff]
    intro o ho hto
    obtain ⟨x,hxo,hxs⟩ := mem_closure_iff.mp ht.1 (o ∩ Ioo a b)
      (ho.inter isOpen_Ioo) ⟨hto,htI⟩
    exact ⟨x,hxo.1,hxs,hxo.2⟩
  · exact fun hi => ht.2 (interior_mono inter_subset_left hi)

/-- Any jointly semialgebraic planar truth set has a uniformly finite time
frontier on an actual regular characteristic. Graph cells, open bands and
one-sided bands all contribute their actual truth, including coincidences. -/
theorem published_uniform_characteristic_pullback_cuts
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover)
    (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity)
    (hNash : PublishedPiecewiseNashExtensions)
    {α : Type} [Finite α] (D : Set (α ⊕ Fin 2 → ℝ))
    (L : Set (α ⊕ Fin 3 → ℝ)) (A : Set (α ⊕ Fin 2 → ℝ))
    (hD : RealDefinable D) (hL : RealDefinable L) (hA : RealDefinable A) :
    ∃ K : ℕ, ∀ (p : α → ℝ) (d : Plane → ℝ) (y : ℝ → ℝ) (a b : ℝ),
      a ≤ b →
      (∀ x ∈ planeFamilyFiber D p, ∀ z, Sum.elim p ![x.2,x.1,z] ∈ L ↔ z = d x) →
      (∀ x ∈ planeFamilyFiber D p, ContDiffAt ℝ 1 d x) →
      (∀ t ∈ Ioo a b, (y t,t) ∈ planeFamilyFiber D p ∧ HasDerivAt y (d (y t,t)) t) →
      ∃ C : Finset ℝ, a ∈ C ∧ b ∈ C ∧ C.card ≤ K ∧
        frontier {t ∈ Ioo a b | (y t,t) ∈ planeFamilyFiber A p} ⊆ C := by
  classical
  obtain ⟨W⟩ := published_joint_planar_cell_cover hCAD hQE A (hQE.finite_sign_description _ hA)
  choose K hK using (fun i => published_uniform_planar_cell_pullback_cuts hCell hHardt hQE hNash
    D L (W.cell i) hD hL (hasPolynomialSignDescription_definable (W.cell_sign i)))
  refine ⟨2 + ∑ i, K i,?_⟩
  intro p d y a b hab hField hReg hODE
  let S (i : Fin W.count) : Set ℝ := {t ∈ Ioo a b | (y t,t) ∈ planeFamilyFiber (W.cell i) p}
  have hEach (i : Fin W.count) : ∃ C : Finset ℝ, C.card ≤ K i ∧ frontier (S i) ⊆ C := by
    obtain ⟨C,_,_,hC,hF⟩ := hK i p d y a b hab (W.fiber_cell i p) hField hReg hODE
    exact ⟨C,hC,hF⟩
  obtain ⟨C,ha,hb,hcard,hF⟩ := combine_truth_cuts (a := a) (b := b) S K hEach
  let T : Set ℝ := {t ∈ Ioo a b | (y t,t) ∈ planeFamilyFiber A p}
  refine ⟨C,ha,hb,hcard,?_⟩
  change frontier T ⊆ C
  have hCover (t : ℝ) : t ∈ T ↔ ∃ i, t ∈ S i := by
    change (t ∈ Ioo a b ∧ Sum.elim p ![y t,t] ∈ A) ↔
      ∃ i, t ∈ Ioo a b ∧ Sum.elim p ![y t,t] ∈ W.cell i
    rw [W.cover]
    exact ⟨fun ⟨ht,i,hi⟩ => ⟨i,ht,hi⟩,fun ⟨i,ht,hi⟩ => ⟨ht,i,hi⟩⟩
  apply frontier_subset_cuts ha hb (fun _ ht => ht.1)
  intro u hu v hv huv hgap
  by_cases hSome : ∃ i, Ioo u v ⊆ S i
  · obtain ⟨i,hi⟩ := hSome
    exact Or.inl (fun t ht => (hCover t).mpr ⟨i,hi ht⟩)
  · push_neg at hSome
    have hNone (i : Fin W.count) : Ioo u v ⊆ (S i)ᶜ :=
      (gap_truth_of_frontier_subset_cuts (hF i) hgap).resolve_left (hSome i)
    exact Or.inr (fun t ht he => by
      obtain ⟨i,hi⟩ := (hCover t).mp he
      exact hNone i ht hi)

/-- The finite cuts control the count on any interval endpoint convention,
including isolated endpoint values. -/
theorem characteristic_pullback_components_with_endpoints
    {S I : Set ℝ} {a b : ℝ} {C : Finset ℝ}
    (hI : I ⊆ Icc a b) (hS : S ⊆ I)
    (ha : a ∈ C) (hb : b ∈ C) (hF : frontier (S ∩ Ioo a b) ⊆ C) :
    Finite (ConnectedComponents S) ∧ Nat.card (ConnectedComponents S) ≤ 2 * C.card :=
  components_le_of_frontier_subset_cuts ha hb (hS.trans hI)
    (frontier_outside_endpoints_of_restrict_interior hI hS ha hb hF)

end PaperI.Characteristic
