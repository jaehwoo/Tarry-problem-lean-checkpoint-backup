import PaperILean.OriginalGaussRQInterior

/-! The artificial cuts are closed and have no planar interior in every
actual phase fiber, including sign-degenerate and empty fibers. -/
noncomputable section
namespace PaperI
open Set Filter Metric
open scoped Topology

private theorem finite_closed_thin_union {α X : Type*} [TopologicalSpace X]
    (J : Finset α) (V : α → Set X) (hc : ∀ i ∈ J, IsClosed (V i))
    (ht : ∀ i ∈ J, interior (V i) = ∅) : interior (⋃ i ∈ J, V i) = ∅ := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert i J hi ih =>
    rw [Finset.set_biUnion_insert,
      interior_union_isClosed_of_interior_empty (hc i (Finset.mem_insert_self _ _))
        (ih (fun j hj => hc j (Finset.mem_insert_of_mem hj)) (fun j hj => ht j (Finset.mem_insert_of_mem hj)))]
    exact ht i (Finset.mem_insert_self _ _)

private theorem eventual_membership_off_closed_frontier {X : Type*} [TopologicalSpace X]
    {D : Set X} (hD : IsClosed D) {x : X} (hx : x ∉ frontier D) :
    ∀ᶠ y in 𝓝 x, (x ∈ D ↔ y ∈ D) := by
  by_cases h : x ∈ D
  · have hi : x ∈ interior D := Classical.byContradiction fun hn => hx ⟨subset_closure h,hn⟩
    filter_upwards [mem_interior_iff_mem_nhds.mp hi] with y hy
    exact iff_of_true h hy
  · filter_upwards [hD.isOpen_compl.mem_nhds h] with y hy
    exact iff_of_false h hy

private theorem realSignEquivalent_of_weak_signs {x y : ℝ} (h₀ : 0 ≤ x ↔ 0 ≤ y)
    (h₁ : x ≤ 0 ↔ y ≤ 0) : RealSignEquivalent x y := by
  have h₁' : 0 < x ↔ 0 < y := by simpa only [not_le] using not_congr h₁
  constructor
  · constructor
    · rintro rfl
      exact le_antisymm (h₁.mp le_rfl) (h₀.mp le_rfl)
    · rintro rfl
      exact le_antisymm (h₁.mpr le_rfl) (h₀.mpr le_rfl)
  · exact h₁'

theorem gauss_sign_frontier_thin {α : Type*} [Finite α] {S : Set (α → ℝ)}
    (hS : HasPolynomialSignDescription S) : interior (frontier S) = ∅ := by
  classical
  obtain ⟨A,hA⟩ := hS
  let P (p : MvPolynomial α ℝ) : Set (α → ℝ) := {x | 0 ≤ MvPolynomial.eval x p}
  let N (p : MvPolynomial α ℝ) : Set (α → ℝ) := {x | MvPolynomial.eval x p ≤ 0}
  have cP (p) : IsClosed (P p) := isClosed_le continuous_const (MvPolynomial.continuous_eval p)
  have cN (p) : IsClosed (N p) := isClosed_le (MvPolynomial.continuous_eval p) continuous_const
  let V (p : MvPolynomial α ℝ) := frontier (P p) ∪ frontier (N p)
  have cV (p) : IsClosed (V p) := isClosed_frontier.union isClosed_frontier
  have tV (p) : interior (V p) = ∅ := by
    rw [show V p = frontier (P p) ∪ frontier (N p) from rfl,
      interior_union_isClosed_of_interior_empty isClosed_frontier (interior_frontier (cN p)),
      interior_frontier (cP p)]
  have hsub : frontier S ⊆ ⋃ p ∈ A, V p := by
    intro x hx
    refine Classical.byContradiction fun hout => ?_
    have hE : ∀ᶠ y in 𝓝 x, ∀ p ∈ A,
        RealSignEquivalent (MvPolynomial.eval x p) (MvPolynomial.eval y p) := by
      rw [eventually_all_finset A]
      intro p hp
      have H : x ∉ V p := fun h => hout (mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨hp,h⟩⟩)
      have hP := eventual_membership_off_closed_frontier (cP p) (fun h => H (Or.inl h))
      have hN := eventual_membership_off_closed_frontier (cN p) (fun h => H (Or.inr h))
      filter_upwards [hP,hN] with y hy hz
      exact realSignEquivalent_of_weak_signs hy hz
    have hs : ∀ᶠ y in 𝓝 x, (x ∈ S ↔ y ∈ S) := hE.mono (fun y hy => hA x y hy)
    by_cases h : x ∈ S
    · have hi : x ∈ interior S := mem_interior_iff_mem_nhds.mpr (hs.mono (fun _ hy => hy.mp h))
      exact hx.2 hi
    · have hi : x ∈ interior Sᶜ := mem_interior_iff_mem_nhds.mpr (hs.mono (fun _ hy => fun hh => h (hy.mpr hh)))
      exact (show x ∉ closure S from by simpa only [interior_compl,mem_compl_iff] using hi) hx.1
  have hin := interior_mono hsub
  rw [finite_closed_thin_union A V (fun p _ => cV p) (fun p _ => tV p)] at hin
  exact subset_empty_iff.mp hin

theorem gauss_cutSkeleton_thin {α J : Type*} [Finite J] [Finite α]
    (charts : J → Set ((α ⊕ Fin 2) → ℝ))
    (hchart : ∀ j, HasPolynomialSignDescription (charts j)) (p : α → ℝ) :
    interior (projectionFiber (originalGaussCutSkeleton charts) p) = ∅ := by
  classical
  letI : Fintype J := Fintype.ofFinite J
  rw [originalGaussCutSkeleton_fiber]
  have h := finite_closed_thin_union (Finset.univ : Finset J)
    (fun i => frontier (projectionFiber (charts i) p))
    (fun _ _ => isClosed_frontier) (fun i _ => by
      obtain ⟨A,hA⟩ := hchart i
      exact gauss_sign_frontier_thin ⟨_,polynomialSignDetermined_projectionFiber p A (charts i) hA⟩)
  simpa only [Finset.mem_univ,iUnion_true] using h

end PaperI
