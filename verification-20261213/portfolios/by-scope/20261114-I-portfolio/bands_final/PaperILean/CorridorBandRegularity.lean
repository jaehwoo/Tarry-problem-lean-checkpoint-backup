import PaperILean.CorridorBandEndpointGraphs

/-! Definable open regular loci for the actual scalar endpoint graphs. -/

namespace PaperI.CorridorBands

open Set FirstOrder
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {α : Type*} (S : Set (α → ℝ)) := (univ : Set ℝ).Definable Language.ring S

def scalarInteriorRelation {α : Type*} (A : Set (α ⊕ Unit → ℝ)) :
    Set (α ⊕ Unit → ℝ) := (scalarClosureRelation Aᶜ)ᶜ

theorem scalarInteriorRelation_definable {α : Type*} [Finite α]
    {A : Set (α ⊕ Unit → ℝ)} (hA : RD A) : RD (scalarInteriorRelation A) :=
  (scalarClosureRelation_definable hA.compl).compl

theorem scalarInteriorRelation_fiber {α : Type*} (A : Set (α ⊕ Unit → ℝ))
    (p : α → ℝ) : scalarProjectionFiber (scalarInteriorRelation A) p =
      interior (scalarProjectionFiber A p) := by
  have hcompl : scalarProjectionFiber Aᶜ p = (scalarProjectionFiber A p)ᶜ := rfl
  ext z
  change z ∈ (closure (scalarProjectionFiber Aᶜ p))ᶜ ↔ _
  rw [hcompl, ← interior_compl, compl_compl]

theorem scalarInteriorRelation_subset {α : Type*} (A : Set (α ⊕ Unit → ℝ)) :
    scalarInteriorRelation A ⊆ A := by
  intro v hv
  let p := v ∘ Sum.inl
  let z := v (Sum.inr ())
  have he : Sum.elim p (fun _ => z) = v := by
    funext i
    cases i with
    | inl a => rfl
    | inr u => cases u; rfl
  have hz : z ∈ scalarProjectionFiber (scalarInteriorRelation A) p := by
    change Sum.elim p (fun _ => z) ∈ scalarInteriorRelation A
    rwa [he]
  rw [scalarInteriorRelation_fiber] at hz
  have h := interior_subset hz
  change Sum.elim p (fun _ => z) ∈ A at h
  rwa [he] at h

/-- Over every parameter, the explicit good locus is open and the discarded
part of the actual graph domain is finite. There is a joint semialgebraic
description before the parameter is selected. -/
theorem published_endpoint_regular_locus (hNash : PublishedPiecewiseNashExtensions)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    {α : Type} [Fintype α] {A : Set ((α ⊕ Unit) ⊕ Unit → ℝ)} (hA : RD A)
    (upper : Bool) :
    ∃ G : Set (α ⊕ Unit → ℝ), RD G ∧
      G ⊆ uniqueGraphDomain (scalarEndpointRelation A upper) ∧
      ∀ p : α → ℝ, IsOpen (scalarProjectionFiber G p) ∧
        AnalyticOnNhd ℝ (fun z => uniqueGraphValue (scalarEndpointRelation A upper)
          (Sum.elim p (fun _ => z))) (scalarProjectionFiber G p) ∧
        (scalarProjectionFiber (uniqueGraphDomain (scalarEndpointRelation A upper)) p \
          scalarProjectionFiber G p).Finite := by
  classical
  obtain ⟨n,V,hV,hcov⟩ := published_endpoint_analytic_pieces hNash hQE hA upper
  let G := ⋃ i, scalarInteriorRelation (V i)
  have hG : RD G := by
    have hi (i : Fin n) : RD (scalarInteriorRelation (V i)) :=
      scalarInteriorRelation_definable (hasPolynomialSignDescription_definable (hV i).1)
    have h := Set.definable_finset_biUnion hi (Finset.univ : Finset (Fin n))
    simpa only [G,Finset.mem_univ,iUnion_true] using h
  refine ⟨G,hG,?_,?_⟩
  · apply iUnion_subset
    intro i
    exact (scalarInteriorRelation_subset (V i)).trans (hV i).2.1
  · intro p
    have hEq : scalarProjectionFiber G p = ⋃ i, interior (scalarProjectionFiber (V i) p) := by
      ext z
      rw [mem_iUnion]
      change Sum.elim p (fun _ => z) ∈ G ↔ _
      rw [mem_iUnion]
      apply exists_congr
      intro i
      change z ∈ scalarProjectionFiber (scalarInteriorRelation (V i)) p ↔ _
      rw [scalarInteriorRelation_fiber]
    refine ⟨hEq.symm ▸ isOpen_iUnion (fun _ => isOpen_interior),?_,?_⟩
    · intro z hz
      rw [hEq,mem_iUnion] at hz
      obtain ⟨i,hi⟩ := hz
      apply analyticAt_scalar_fiber_of_not_mem_frontier (hV i).2.2 p z (interior_subset hi)
      exact fun h => h.2 hi
    · apply (Set.finite_iUnion (fun i => published_scalar_fiber_frontier_finite hCell (V i)
        (hV i).1 p)).subset
      intro z hz
      obtain ⟨i,hi⟩ := hcov _ hz.1
      apply mem_iUnion.mpr
      refine ⟨i,subset_closure hi,?_⟩
      intro hin
      exact hz.2 (hEq.symm ▸ mem_iUnion.mpr ⟨i,hin⟩)

end

end PaperI.CorridorBands
