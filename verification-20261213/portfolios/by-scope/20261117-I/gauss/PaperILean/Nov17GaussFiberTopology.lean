import PaperILean.RegularCoefficientFiberBounds

/-! Uniform cardinality for the locally isolated points of a definable
fiber. The remaining part of that fiber may have positive dimension. -/

noncomputable section
namespace PaperI.GaussAtlas

open Set Filter FirstOrder
open scoped Topology

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

theorem uniform_isolated_fiber_cardinality
    (hCells : PublishedSemialgebraicCellDecomposition)
    (hHardt : PublishedSemialgebraicHardtTriviality) (hQQE : PublishedQuantitativeRealQE)
    {ι κ : Type} [Finite ι] [Finite κ] (S : Set (ι ⊕ κ → ℝ))
    (hS : (univ : Set ℝ).Definable Language.ring S) :
    ∃ N : ℕ, ∀ (p : ι → ℝ) (U : Set (κ → ℝ)),
      U ⊆ projectionFiber S p →
      (∀ x ∈ U, ∀ᶠ z in 𝓝 x, z ∈ projectionFiber S p → z=x) →
      U.encard≤N := by
  obtain ⟨N,hN⟩ := published_definable_component_and_geometric_fiber_bound hCells hHardt hQQE S hS
  refine ⟨N,?_⟩
  intro p U hU hIso
  let X := projectionFiber S p
  let L : U → X := fun x => ⟨x,hU x.property⟩
  let C : U → ConnectedComponents X := fun x => L x
  have singleton_component (x : U) : connectedComponent (L x)={L x} := by
    have hOpen : IsOpen ({L x} : Set X) := by
      rw [isOpen_singleton_iff_nhds_eq_pure,le_antisymm_iff]
      refine ⟨?_,pure_le_nhds _⟩
      apply le_pure_iff.mpr
      have hc : ContinuousAt (fun z : X => z.val) (L x) := continuous_subtype_val.continuousAt
      have h := hc.eventually (hIso x x.property)
      exact h.mono (fun y hy => Subtype.ext (hy y.property))
    exact subset_antisymm
      (IsClopen.connectedComponent_subset ⟨isClosed_singleton,hOpen⟩ (mem_singleton _))
      (singleton_subset_iff.mpr mem_connectedComponent)
  have hInj : Function.Injective C := by
    intro a b h
    have he := ConnectedComponents.coe_eq_coe'.mp h
    rw [singleton_component b] at he
    exact Subtype.ext (congrArg (fun z : X => z.val) (mem_singleton_iff.mp he : L a = L b))
  have hBound := (hN p).1
  letI : Finite (ConnectedComponents X) := hBound.1
  letI : Finite U := Finite.of_injective C hInj
  letI : Fintype U := Fintype.ofFinite U
  rw [← Set.coe_fintypeCard,Nat.cast_le]
  exact (Nat.card_eq_fintype_card (α:=U)).symm.trans_le
    ((Nat.card_le_card_of_injective C hInj).trans hBound.2)

theorem hasFDerivAt_eventually_eq_at_regular {κ : Type} [Fintype κ]
    {T : (κ → ℝ) → (κ → ℝ)} {x : κ → ℝ} {L : (κ → ℝ) →L[ℝ] (κ → ℝ)}
    (h : HasFDerivAt T L x) (hL : L.det ≠ 0) :
    ∀ᶠ y in 𝓝 x, T y = T x → y=x := by
  let E := L.toContinuousLinearEquivOfDetNeZero hL
  have hb : ∃ K : ℝ, ∀ z, ‖z‖ ≤ K * ‖L z‖ := by
    refine ⟨‖(E.symm : (κ → ℝ) →L[ℝ] (κ → ℝ))‖, ?_⟩
    intro z
    have h := (E.symm : (κ → ℝ) →L[ℝ] (κ → ℝ)).le_opNorm (E z)
    change ‖E.symm (E z)‖ ≤ _ at h
    rw [E.symm_apply_apply] at h
    exact h
  have ht := h.eventually_ne (c:=T x) hb
  rw [eventually_nhdsWithin_iff] at ht
  exact ht.mono (fun y hy he => by
    by_contra hne
    exact hy (by simpa using hne) he)

end PaperI.GaussAtlas
