import PaperILean.CharacteristicUniformGraph

noncomputable section

namespace PaperI.Characteristic

open Set FirstOrder BoundedCharacteristic
open scoped Topology
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

theorem scalarCell_frontier_bound {B : Set ℝ} (h : IsScalarCylindricalCell B) :
    (frontier B).Finite ∧ Nat.card (frontier B) ≤ 2 := by
  classical
  have hSingle (x : ℝ) : (frontier ({x} : Set ℝ)).Finite ∧
      Nat.card (frontier ({x} : Set ℝ)) ≤ 2 := by
    rw [show ({x} : Set ℝ) = Icc x x from (Icc_self x).symm,frontier_Icc le_rfl,Set.pair_eq_singleton]
    exact ⟨finite_singleton x,(Nat.card_of_subsingleton (⟨x,rfl⟩ : ({x} : Set ℝ))).le.trans (by decide)⟩
  rcases h with ⟨x,rfl⟩ | ⟨u,v,huv,rfl⟩ | ⟨u,rfl⟩ | ⟨v,rfl⟩ | rfl
  · exact hSingle x
  · rw [frontier_Ioo huv]
    refine ⟨(finite_singleton v).insert u, ?_⟩
    have he : ((finite_singleton v).insert u).toFinset = {u,v} := by ext z; simp
    rw [Nat.card_eq_card_finite_toFinset ((finite_singleton v).insert u),he]
    exact Finset.card_le_two
  · rw [frontier_Ioi]
    exact ⟨finite_singleton u,(Nat.card_of_subsingleton (⟨u,rfl⟩ : ({u} : Set ℝ))).le.trans (by decide)⟩
  · rw [frontier_Iio]
    exact ⟨finite_singleton v,(Nat.card_of_subsingleton (⟨v,rfl⟩ : ({v} : Set ℝ))).le.trans (by decide)⟩
  · simp [Nat.card_eq_card_finite_toFinset]

private theorem merge_two_graph_cuts {y l r : ℝ → ℝ} {B : Set ℝ}
    {a b : ℝ} (C E : Finset ℝ) (haC : a ∈ C) (hbC : b ∈ C)
    (haE : a ∈ E) (hbE : b ∈ E)
    (hC : ∀ c ∈ C, c ∈ Icc a b) (hE : ∀ c ∈ E, c ∈ Icc a b)
    (hCL : ∀ u ∈ C, ∀ v ∈ C, u < v → (∀ c ∈ C, c ∉ Ioo u v) →
      Ioo u v ⊆ Bᶜ ∨ (Ioo u v ⊆ B ∧ ConstantComparisonOn y l (Ioo u v)))
    (hER : ∀ u ∈ E, ∀ v ∈ E, u < v → (∀ c ∈ E, c ∉ Ioo u v) →
      Ioo u v ⊆ Bᶜ ∨ (Ioo u v ⊆ B ∧ ConstantComparisonOn y r (Ioo u v))) :
    ∀ u ∈ C ∪ E, ∀ v ∈ C ∪ E, u < v → (∀ c ∈ C ∪ E, c ∉ Ioo u v) →
      Ioo u v ⊆ Bᶜ ∨ (Ioo u v ⊆ B ∧ ConstantComparisonOn y l (Ioo u v) ∧
        ConstantComparisonOn y r (Ioo u v)) := by
  classical
  intro u hu v hv huv hgap
  have hu' := (Finset.mem_union.mp hu).elim (hC u) (hE u)
  have hv' := (Finset.mem_union.mp hv).elim (hC v) (hE v)
  obtain ⟨l₀,hl₀,l₁,hl₁,hlu,hlv,hll,hgl⟩ := exists_consecutive_cuts_containing C haC hbC
    hu'.1 hv'.2 huv (fun c hc => hgap c (Finset.mem_union_left _ hc))
  obtain ⟨r₀,hr₀,r₁,hr₁,hru,hrv,hrr,hgr⟩ := exists_consecutive_cuts_containing E haE hbE
    hu'.1 hv'.2 huv (fun c hc => hgap c (Finset.mem_union_right _ hc))
  have hSl : Ioo u v ⊆ Ioo l₀ l₁ := Ioo_subset_Ioo hlu hlv
  have hSr : Ioo u v ⊆ Ioo r₀ r₁ := Ioo_subset_Ioo hru hrv
  rcases hCL l₀ hl₀ l₁ hl₁ hll hgl with h | ⟨hB,hL⟩
  · exact Or.inl (hSl.trans h)
  rcases hER r₀ hr₀ r₁ hr₁ hrr hgr with h | ⟨_,hR⟩
  · exact Or.inl (hSr.trans h)
  exact Or.inr ⟨hSl.trans hB,constantComparisonOn_mono hL hSl,constantComparisonOn_mono hR hSr⟩

private theorem graphComparison_equality_truth {y ψ : ℝ → ℝ} {B J : Set ℝ}
    (h : J ⊆ Bᶜ ∨ (J ⊆ B ∧ ConstantComparisonOn y ψ J)) :
    J ⊆ {t ∈ B | y t = ψ t} ∨ J ⊆ ({t ∈ B | y t = ψ t} : Set ℝ)ᶜ := by
  rcases h with h | ⟨hB,h | h | h⟩
  · exact Or.inr (fun t ht he => h ht he.1)
  · exact Or.inr (fun t ht he => (h t ht).ne he.2)
  · exact Or.inl (fun t ht => ⟨hB ht,h t ht⟩)
  · exact Or.inr (fun t ht he => (h t ht).ne he.2.symm)

private theorem graphComparison_lower_truth {y ψ : ℝ → ℝ} {B J : Set ℝ}
    (h : J ⊆ Bᶜ ∨ (J ⊆ B ∧ ConstantComparisonOn y ψ J)) :
    J ⊆ {t ∈ B | ψ t < y t} ∨ J ⊆ ({t ∈ B | ψ t < y t} : Set ℝ)ᶜ := by
  rcases h with h | ⟨hB,h | h | h⟩
  · exact Or.inr (fun t ht he => h ht he.1)
  · exact Or.inr (fun t ht he => (not_lt_of_ge (h t ht).le) he.2)
  · exact Or.inr (fun t ht he => (not_lt_of_ge (h t ht).le) he.2)
  · exact Or.inl (fun t ht => ⟨hB ht,h t ht⟩)

private theorem graphComparison_upper_truth {y ψ : ℝ → ℝ} {B J : Set ℝ}
    (h : J ⊆ Bᶜ ∨ (J ⊆ B ∧ ConstantComparisonOn y ψ J)) :
    J ⊆ {t ∈ B | y t < ψ t} ∨ J ⊆ ({t ∈ B | y t < ψ t} : Set ℝ)ᶜ := by
  rcases h with h | ⟨hB,h | h | h⟩
  · exact Or.inr (fun t ht he => h ht he.1)
  · exact Or.inl (fun t ht => ⟨hB ht,h t ht⟩)
  · exact Or.inr (fun t ht he => (h t ht).not_lt he.2)
  · exact Or.inr (fun t ht he => (not_lt_of_ge (h t ht).le) he.2)

private theorem intersect_truth {S T J : Set ℝ}
    (hS : J ⊆ S ∨ J ⊆ Sᶜ) (hT : J ⊆ T ∨ J ⊆ Tᶜ) :
    J ⊆ S ∩ T ∨ J ⊆ (S ∩ T)ᶜ := by
  rcases hS with hS | hS
  · rcases hT with hT | hT
    · exact Or.inl (subset_inter hS hT)
    · exact Or.inr (fun _ ht h => hT ht h.2)
  · exact Or.inr (fun _ ht h => hS ht h.1)

private theorem lift_truth_on_cut_gaps {S J : Set ℝ} {a b u v : ℝ}
    (hS : ∀ t ∈ J, (t ∈ S ↔ (t ∈ Ioo a b ∧ t ∈ T)))
    (hsub : Ioo u v ⊆ J) (hI : Ioo u v ⊆ Ioo a b)
    (hTruth : Ioo u v ⊆ T ∨ Ioo u v ⊆ Tᶜ) :
    Ioo u v ⊆ S ∨ Ioo u v ⊆ Sᶜ := by
  rcases hTruth with h | h
  · exact Or.inl (fun t ht => (hS t (hsub ht)).mpr ⟨hI ht,h ht⟩)
  · exact Or.inr (fun t ht hmem => h ht ((hS t (hsub ht)).mp hmem).2)

/-- Pullback of an actual planar cylindrical cell is constant on a uniformly
bounded finite subdivision of the trajectory time interval, including
unbounded vertical bands. Its two possible boundary graphs are joint. -/
theorem published_uniform_planar_cell_pullback_cuts
    (hCell : PublishedFiniteConnectedCover)
    (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity)
    (hNash : PublishedPiecewiseNashExtensions)
    {α : Type} [Finite α] (D : Set (α ⊕ Fin 2 → ℝ))
    (L : Set (α ⊕ Fin 3 → ℝ)) (A : Set (α ⊕ Fin 2 → ℝ))
    (hD : RealDefinable D) (hL : RealDefinable L) (hA : RealDefinable A) :
    ∃ K : ℕ, ∀ (p : α → ℝ) (d : Plane → ℝ) (y : ℝ → ℝ) (a b : ℝ),
      a ≤ b →
      (projectionFiber A p = ∅ ∨ IsPlanarCylindricalCell (projectionFiber A p)) →
      (∀ x ∈ planeFamilyFiber D p, ∀ z, Sum.elim p ![x.2,x.1,z] ∈ L ↔ z = d x) →
      (∀ x ∈ planeFamilyFiber D p, ContDiffAt ℝ 1 d x) →
      (∀ t ∈ Ioo a b, (y t,t) ∈ planeFamilyFiber D p ∧ HasDerivAt y (d (y t,t)) t) →
      ∃ C : Finset ℝ, a ∈ C ∧ b ∈ C ∧ C.card ≤ K ∧
        frontier {t ∈ Ioo a b | (y t,t) ∈ planeFamilyFiber A p} ⊆ C := by
  classical
  obtain ⟨K₀,hK₀⟩ := published_uniform_graph_comparison_cuts hCell hHardt hQE hNash D L
    (verticalBoundaryGraph A 0) hD hL (verticalBoundaryGraph_definable hA 0)
  obtain ⟨K₁,hK₁⟩ := published_uniform_graph_comparison_cuts hCell hHardt hQE hNash D L
    (verticalBoundaryGraph A 1) hD hL (verticalBoundaryGraph_definable hA 1)
  refine ⟨4 + K₀ + K₁,?_⟩
  intro p d y a b hab hCellShape hField hReg hODE
  let S : Set ℝ := {t ∈ Ioo a b | (y t,t) ∈ planeFamilyFiber A p}
  have hS : S ⊆ Ioo a b := fun _ h => h.1
  rcases hCellShape with hempty | ⟨B,hB,hs⟩
  · have he : S = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro t ht
      have hm : ![y t,t] ∈ projectionFiber A p := ht.2
      rw [hempty] at hm
      exact hm
    refine ⟨{a,b},by simp,by simp,?_,?_⟩
    · exact (Finset.card_le_two).trans (by omega)
    · change frontier S ⊆ _
      rw [he,frontier_empty]
      exact empty_subset _
  have hBF := scalarCell_frontier_bound hB
  have hShape {P : (Fin 2 → ℝ) → Prop} (he : projectionFiber A p = {x | P x}) (x : ℝ × ℝ) :
      x ∈ planeFamilyFiber A p ↔ P ![x.1,x.2] := by
    change ![x.1,x.2] ∈ projectionFiber A p ↔ _
    rw [he,mem_setOf_eq]
  have hZero (ψ : ℝ → ℝ) (hf : ∀ t ∈ B, ∀ z, Sum.elim p ![t,z] ∈
      verticalBoundaryGraph A 0 ↔ z = ψ t) :=
    hK₀ p d y a b B ψ hab hBF.1 hBF.2 hf hField hReg hODE
  have hOne (ψ : ℝ → ℝ) (hf : ∀ t ∈ B, ∀ z, Sum.elim p ![t,z] ∈
      verticalBoundaryGraph A 1 ↔ z = ψ t) :=
    hK₁ p d y a b B ψ hab hBF.1 hBF.2 hf hField hReg hODE
  have hClose {T : Set ℝ} (C : Finset ℝ) (ha : a ∈ C) (hb : b ∈ C)
      (hC : ∀ c ∈ C, c ∈ Icc a b) (hcard : C.card ≤ 4 + K₀ + K₁)
      (he : ∀ t : ℝ, t ∈ S ↔ (t ∈ Ioo a b ∧ t ∈ T))
      (hTruth : ∀ u ∈ C, ∀ v ∈ C, u < v → (∀ c ∈ C, c ∉ Ioo u v) →
        Ioo u v ⊆ T ∨ Ioo u v ⊆ Tᶜ) :
      ∃ C : Finset ℝ, a ∈ C ∧ b ∈ C ∧ C.card ≤ 4 + K₀ + K₁ ∧ frontier S ⊆ C := by
    refine ⟨C,ha,hb,hcard,frontier_subset_cuts ha hb hS ?_⟩
    intro u hu v hv huv hgap
    exact lift_truth_on_cut_gaps (fun t _ => he t) subset_rfl
      (Ioo_subset_Ioo (hC u hu).1 (hC v hv).2) (hTruth u hu v hv huv hgap)
  rcases hs with hGraph | hBetween | hAbove | hBelow | hAll
  · obtain ⟨ψ,_,he⟩ := hGraph
    have hr (t : ℝ) (ht : t ∈ B) :
        {x | (x,t) ∈ planeFamilyFiber A p} = {ψ t} := by
      ext x
      simpa only [mem_setOf_eq,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
        ht,true_and,mem_singleton_iff] using hShape he (x,t)
    have hRep : ∀ t ∈ B, ∀ x, Sum.elim p ![t,x] ∈ verticalBoundaryGraph A 0 ↔ x = ψ t := by
      intro t ht x
      apply verticalBoundaryGraph_realize_singleton
      have hsingle : frontier ({ψ t} : Set ℝ) = {ψ t} := by
        nth_rw 1 [← Icc_self (ψ t)]
        rw [frontier_Icc le_rfl,Set.pair_eq_singleton]
      rw [hr t ht,hsingle]
    obtain ⟨C,ha,hb,hC,hcard,hgap⟩ := hZero ψ hRep
    refine hClose (T := {t ∈ B | y t = ψ t}) C ha hb hC (hcard.trans (by omega)) ?_ ?_
    · intro t
      have hh := hShape he (y t,t)
      simp only [S,mem_setOf_eq,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one] at hh ⊢
      rw [hh]
    · exact fun u hu v hv huv hnone => graphComparison_equality_truth (hgap u hu v hv huv hnone)
  · obtain ⟨l,r,_,_,hlr,he⟩ := hBetween
    have hr (t : ℝ) (ht : t ∈ B) :
        {x | (x,t) ∈ planeFamilyFiber A p} = Ioo (l t) (r t) := by
      ext x
      simpa only [mem_setOf_eq,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
        ht,true_and,mem_Ioo] using hShape he (x,t)
    have hRep (t : ℝ) (ht : t ∈ B) (x : ℝ) :=
      verticalBoundaryGraph_realize_pair A p (hlr t ht)
        (show frontier {x | (x,t) ∈ planeFamilyFiber A p} = {l t,r t} by
          rw [hr t ht,frontier_Ioo (hlr t ht)]) x
    obtain ⟨C,haC,hbC,hC,hCcard,hCgap⟩ := hZero l (fun t ht x => (hRep t ht x).1)
    obtain ⟨E,haE,hbE,hE,hEcard,hEgap⟩ := hOne r (fun t ht x => (hRep t ht x).2)
    refine hClose (T := {t ∈ B | l t < y t} ∩ {t ∈ B | y t < r t})
      (C ∪ E) (Finset.mem_union_left _ haC) (Finset.mem_union_left _ hbC)
      (fun t ht => (Finset.mem_union.mp ht).elim (hC t) (hE t))
      ((Finset.card_union_le _ _).trans (by omega)) ?_ ?_
    · intro t
      have hh := hShape he (y t,t)
      simp only [S,mem_inter_iff,mem_setOf_eq,Matrix.cons_val_zero,Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hh ⊢
      rw [hh]
      tauto
    · intro u hu v hv huv hnone
      rcases merge_two_graph_cuts C E haC hbC haE hbE hC hE hCgap hEgap u hu v hv huv hnone
        with h | ⟨hB,hL,hR⟩
      · exact intersect_truth (graphComparison_lower_truth (Or.inl h))
          (graphComparison_upper_truth (Or.inl h))
      · exact intersect_truth (graphComparison_lower_truth (Or.inr ⟨hB,hL⟩))
          (graphComparison_upper_truth (Or.inr ⟨hB,hR⟩))
  · obtain ⟨ψ,_,he⟩ := hAbove
    have hr (t : ℝ) (ht : t ∈ B) :
        {x | (x,t) ∈ planeFamilyFiber A p} = Ioi (ψ t) := by
      ext x
      simpa only [mem_setOf_eq,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
        ht,true_and,mem_Ioi] using hShape he (x,t)
    have hRep : ∀ t ∈ B, ∀ x, Sum.elim p ![t,x] ∈ verticalBoundaryGraph A 0 ↔ x = ψ t := by
      intro t ht x
      apply verticalBoundaryGraph_realize_singleton
      rw [hr t ht,frontier_Ioi]
    obtain ⟨C,ha,hb,hC,hcard,hgap⟩ := hZero ψ hRep
    refine hClose (T := {t ∈ B | ψ t < y t}) C ha hb hC (hcard.trans (by omega)) ?_ ?_
    · intro t
      have hh := hShape he (y t,t)
      simp only [S,mem_setOf_eq,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one] at hh ⊢
      rw [hh]
    · exact fun u hu v hv huv hnone => graphComparison_lower_truth (hgap u hu v hv huv hnone)
  · obtain ⟨ψ,_,he⟩ := hBelow
    have hr (t : ℝ) (ht : t ∈ B) :
        {x | (x,t) ∈ planeFamilyFiber A p} = Iio (ψ t) := by
      ext x
      simpa only [mem_setOf_eq,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
        ht,true_and,mem_Iio] using hShape he (x,t)
    have hRep : ∀ t ∈ B, ∀ x, Sum.elim p ![t,x] ∈ verticalBoundaryGraph A 0 ↔ x = ψ t := by
      intro t ht x
      apply verticalBoundaryGraph_realize_singleton
      rw [hr t ht,frontier_Iio]
    obtain ⟨C,ha,hb,hC,hcard,hgap⟩ := hZero ψ hRep
    refine hClose (T := {t ∈ B | y t < ψ t}) C ha hb hC (hcard.trans (by omega)) ?_ ?_
    · intro t
      have hh := hShape he (y t,t)
      simp only [S,mem_setOf_eq,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one] at hh ⊢
      rw [hh]
    · exact fun u hu v hv huv hnone => graphComparison_upper_truth (hgap u hu v hv huv hnone)
  · obtain ⟨C,ha,hb,hC,hcard,hgap⟩ := exists_interval_cut_set_of_finite_bad_sets
        (fun _ : Unit => frontier B) (fun _ => 2) (fun _ => hBF.1) (fun _ => hBF.2) hab
    refine hClose (T := B) C ha hb hC (hcard.trans (by simp; omega)) ?_ ?_
    · intro t
      have hh := hShape hAll (y t,t)
      simp only [S,mem_setOf_eq,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one] at hh ⊢
      rw [hh]
    · intro u hu v hv huv hnone
      exact preconnected_subset_or_subset_compl_of_avoids_frontier isPreconnected_Ioo
        (hgap u hu v hv huv hnone ())

end PaperI.Characteristic
