import WeightedEstimate
import PhysicalFrame
import PaperILean.CompleteJetTaylorTransport

/-! Paper II 157–166 and 535–550. Ordered indices, including all repeats.
The Hessian and third derivative have no factorial in their entries. -/
noncomputable section
namespace PaperII.Regular
open PaperI Finset

def pairSlots : (I × I) ≃ (Fin 2 → I) where
  toFun x := ![x.1,x.2]
  invFun a := (a 0,a 1)
  left_inv _ := rfl
  right_inv a := by funext i; fin_cases i <;> rfl

def tripleSlots : (I × I × I) ≃ (Fin 3 → I) where
  toFun x := ![x.1,x.2.1,x.2.2]
  invFun a := (a 0,a 1,a 2)
  left_inv _ := rfl
  right_inv a := by funext i; fin_cases i <;> rfl

variable (P : CoefficientSpace 3) (c : PhysicalSpace) (B : PositiveFrame)

def cubicArray : Jet :=
  (tensor (B.val.transpose.mulVec (phaseCoordinateGradient P c)),
   tensor (fun ij => jetTensorComponent P c B.val 2 (pairSlots ij)),
   tensor (fun ijk => jetTensorComponent P c B.val 3 (tripleSlots ijk)))

theorem cubicArray_norms :
    ‖(cubicArray P c B).1‖ = linearJetEuclideanNorm P c B.val ∧
    ‖(cubicArray P c B).2.1‖ = jetTensorHSNorm P c B.val 2 ∧
    ‖(cubicArray P c B).2.2‖ = jetTensorHSNorm P c B.val 3 := by
  simp only [cubicArray, linearJetEuclideanNorm, jetTensorHSNorm, EuclideanSpace.norm_eq,
    tensor_get, Real.norm_eq_abs, sq_abs]
  exact ⟨trivial, congrArg Real.sqrt (Equiv.sum_comp pairSlots
    (fun a => (jetTensorComponent P c B.val 2 a)^2)),
    congrArg Real.sqrt (Equiv.sum_comp tripleSlots
    (fun a => (jetTensorComponent P c B.val 3 a)^2))⟩

#print axioms cubicArray_norms
