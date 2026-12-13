import PaperILean.OriginalGaussRQModelFamily

/-! Fixed joint domains for off-cut roots with variable numerical model stops. -/
noncomputable section
namespace PaperI
open Set FirstOrder
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

def gaussFamilyInteriorDomain {k n : ℕ} (family : GaussRQModelFamily k)
    (C : CylindricalFiniteGraphCover 2 (gaussBoundedCarrier k) (gaussActualTargetRegular k n))
    (i : Fin C.count) : Set ((GaussCutPhaseParam k ⊕ Fin 2) → ℝ) :=
  {x | x ∘ Sum.inr ∈ interior (projectionFiber
    (projectionDomain (selectedFunctionGraph (C.domain i) (C.sectionMap i) ∩ gaussFamilyJointOuter k n family))
    (x ∘ Sum.inl))}

theorem gauss_familyInteriorDomain_definable {k n : ℕ} (family : GaussRQModelFamily k)
    (C : CylindricalFiniteGraphCover 2 (gaussBoundedCarrier k) (gaussActualTargetRegular k n))
    (i : Fin C.count) (hf : (univ : Set ℝ).Definable Language.ring family) :
    (univ : Set ℝ).Definable Language.ring (gaussFamilyInteriorDomain family C i) :=
  originalGauss_interior_fiber_definable _ (realDefinable_exists
    ((hasPolynomialSignDescription_definable (C.graph_sign i)).inter (gauss_family_jointOuter_definable family hf)))

theorem gauss_familyInteriorDomain_fiber {k n : ℕ} (family : GaussRQModelFamily k)
    (C : CylindricalFiniteGraphCover 2 (gaussBoundedCarrier k) (gaussActualTargetRegular k n))
    (i : Fin C.count) (p : GaussCutPhaseParam k → ℝ) :
    projectionFiber (gaussFamilyInteriorDomain family C i) p =
      projectionFiber (gaussJointInteriorDomain (gaussModelsAt family p) C i) p := by
  let G := selectedFunctionGraph (C.domain i) (C.sectionMap i)
  have E : projectionFiber (projectionDomain (G ∩ gaussFamilyJointOuter k n family)) p =
      projectionFiber (projectionDomain (G ∩ gaussJointOriginalOuter k n (gaussModelsAt family p))) p := by
    ext a
    rfl
  ext a
  change a ∈ interior (projectionFiber (projectionDomain (G ∩ gaussFamilyJointOuter k n family)) p) ↔
    a ∈ interior (projectionFiber (projectionDomain (G ∩ gaussJointOriginalOuter k n (gaussModelsAt family p))) p)
  rw [E]

end PaperI
