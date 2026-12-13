import PaperILean.CommonNullCellGeometry

/-! Graphs for the actual horizontal section endpoints, midpoint and
vertical interval of a jointly defined cell. -/

namespace PaperI.CommonNullAssignment

open Set FirstOrder
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ModerateCorridor
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {α : Type*} (S : Set (α → ℝ)) := (univ : Set ℝ).Definable Language.ring S

def horizontalProjection {α : Type} (C : SideGraph α) : Set ((α ⊕ Unit) → ℝ) :=
  {u | (scalarProjectionFiber C u).Nonempty}

theorem horizontalProjection_definable {α : Type} [Finite α] {C : SideGraph α} (hC : RD C) :
    RD (horizontalProjection C) := scalarDomain_definable hC

def verticalGraph {α : Type} (C : SideGraph α) (upper : Bool) : Set ((α ⊕ Unit) → ℝ) :=
  scalarEndpointRelation (horizontalProjection C) upper

theorem verticalGraph_definable {α : Type} [Finite α] {C : SideGraph α} (hC : RD C) (upper : Bool) :
    RD (verticalGraph C upper) := scalarEndpointRelation_definable (horizontalProjection_definable hC) upper

theorem horizontalProjection_heights {α : Type} (C : SideGraph α) (p : α → ℝ) :
    scalarProjectionFiber (horizontalProjection C) p = ShortProjectionCaps.heights (planeFiber C p) := by
  ext z
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨(y,z),hy,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨q.1,hq⟩

theorem actual_corridor_side_readout {α : Type} {C : SideGraph α} {p : α → ℝ}
    {a b : ℝ} {l r : ℝ → ℝ} (hC : planeFiber C p=graphCorridor a b l r)
    (hW : ∀ z ∈ Ioo a b, l z < r z) (upper : Bool) :
    SideReadout (scalarEndpointRelation C upper) p (if upper then r else l) a b := by
  intro z hz y
  have hh : scalarProjectionFiber C (Sum.elim p (fun _ => z)) = Ioo (l z) (r z) := by
    ext u
    change (u,z) ∈ planeFiber C p ↔ _
    rw [hC]
    simp only [graphCorridor,mem_setOf_eq,hz,true_and]
  have hc : closure (scalarProjectionFiber C (Sum.elim p (fun _ => z))) = Icc (l z) (r z) := by
    rw [hh,closure_Ioo (hW z hz).ne]
  cases upper <;> exact scalarEndpointRelation_realize _ _ _ hc (hW z hz).le

theorem actual_graph_arc_side_readout {α : Type} {C : SideGraph α} {p : α → ℝ}
    {a b : ℝ} {Γ : ℝ → ℝ} (hC : planeFiber C p=graphArc a b Γ) (upper : Bool) :
    SideReadout (scalarEndpointRelation C upper) p Γ a b := by
  intro z hz y
  have hh : scalarProjectionFiber C (Sum.elim p (fun _ => z)) = {Γ z} := by
    ext u
    change (u,z) ∈ planeFiber C p ↔ _
    rw [hC]
    simp only [graphArc,mem_setOf_eq,hz,true_and,mem_singleton_iff]
  have hc : closure (scalarProjectionFiber C (Sum.elim p (fun _ => z))) = Icc (Γ z) (Γ z) := by
    rw [hh,closure_singleton,Icc_self]
  cases upper <;> exact scalarEndpointRelation_realize _ _ _ hc le_rfl

theorem actual_cell_vertical_readout {α : Type} {C : SideGraph α} {p : α → ℝ} {a b z : ℝ}
    (he : closure (ShortProjectionCaps.heights (planeFiber C p)) = Icc a b) (hab : a ≤ b) (upper : Bool) :
    Sum.elim p (fun _ => z) ∈ verticalGraph C upper ↔ z = if upper then b else a := by
  apply scalarEndpointRelation_realize _ _ _ _ hab
  rwa [horizontalProjection_heights]

end

end PaperI.CommonNullAssignment
