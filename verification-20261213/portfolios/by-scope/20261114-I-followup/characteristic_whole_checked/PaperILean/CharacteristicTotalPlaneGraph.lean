import PaperILean.CharacteristicRelativeGraphs

noncomputable section

namespace PaperI.Characteristic

open Set FirstOrder BoundedCharacteristic
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- Totalize by zero outside the actual unique-output region of a joint planar
relation. This leaves all represented values unchanged. -/
def totalPlaneGraph {α : Type} (G : Set (α ⊕ Fin 3 → ℝ)) :
    Set (α ⊕ Fin 3 → ℝ) :=
  {v | Sum.elim (Sum.elim (v ∘ Sum.inl) ![v (Sum.inr 0),v (Sum.inr 1)])
      (fun _ : Unit => v (Sum.inr 2)) ∈
    uniqueGraphRelation (planeGraphAsUnit G) ∪
      {w | w ∘ Sum.inl ∉ uniqueGraphDomain (planeGraphAsUnit G) ∧ w (Sum.inr ()) = 0}}

theorem totalPlaneGraph_definable {α : Type} [Finite α]
    {G : Set (α ⊕ Fin 3 → ℝ)} (hG : RealDefinable G) :
    RealDefinable (totalPlaneGraph G) := by
  let A := planeGraphAsUnit G
  let e : (α ⊕ Fin 2) ⊕ Unit → α ⊕ Fin 3 :=
    Sum.elim (Sum.elim Sum.inl ![Sum.inr 0,Sum.inr 1]) (fun _ => Sum.inr 2)
  have hA := planeGraphAsUnit_definable hG
  have hD := uniqueGraphDomain_definable hA
  have hZ : RealDefinable {w : (α ⊕ Fin 2) ⊕ Unit → ℝ | w (Sum.inr ()) = 0} := by
    simpa only [MvPolynomial.eval_X] using realPolynomial_zero_definable
      (MvPolynomial.X (Sum.inr () : (α ⊕ Fin 2) ⊕ Unit))
  convert (((uniqueGraphRelation_definable hA).union
      ((hD.preimage_comp Sum.inl).compl.inter hZ)).preimage_comp e) using 1

theorem totalPlaneGraph_realize {α : Type} (G : Set (α ⊕ Fin 3 → ℝ))
    (p : α → ℝ) (x : Plane) (z : ℝ) :
    Sum.elim p ![x.1,x.2,z] ∈ totalPlaneGraph G ↔ z = planeGraphValue G p x := by
  classical
  change Sum.elim (Sum.elim p ![x.1,x.2]) (fun _ : Unit => z) ∈
    uniqueGraphRelation (planeGraphAsUnit G) ∪ _ ↔ _
  rw [uniqueGraphRelation_eq_graph]
  simp only [planeGraphValue, mem_union, mem_setOf_eq, Sum.elim_comp_inl, Sum.elim_inr]
  by_cases h : Sum.elim p ![x.1,x.2] ∈ uniqueGraphDomain (planeGraphAsUnit G)
  · simp [h]
  · simp [h,uniqueGraphValue]

end PaperI.Characteristic
