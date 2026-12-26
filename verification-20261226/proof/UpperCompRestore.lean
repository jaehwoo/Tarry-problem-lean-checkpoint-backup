import PaperILean.OriginalFullParentCoreOuterFormula

/- The saved InnerFormula object refers to these public names. These
two declarations reproduce the polynomial and proof from the November
RootSelection source at lines 31–38, with public visibility. -/
noncomputable section
namespace PaperI.FullParentCore
open Set Metric FirstOrder PaperI.BoundedCharacteristic
open scoped Classical Matrix
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing
def polynomialUpperComp {α : Type*} (g h : Fin 6 → MvPolynomial α ℝ) : Fin 6 → MvPolynomial α ℝ :=
  ![g 0+h 0,g 1+h 1+g 0*h 3,g 2+h 2+g 0*h 4+g 1*h 5,g 3+h 3,g 4+h 4+g 3*h 5,g 5+h 5]

theorem polynomialUpperComp_eval {α : Type*} (g h : Fin 6 → MvPolynomial α ℝ) (v : α → ℝ) :
    (fun i => MvPolynomial.eval v (polynomialUpperComp g h i)) =
      originalUpperAffineComp (fun i => MvPolynomial.eval v (g i)) (fun i => MvPolynomial.eval v (h i)) := by
  funext i
  fin_cases i <;> simp [polynomialUpperComp,originalUpperAffineComp]

#print axioms polynomialUpperComp
#print axioms polynomialUpperComp_eval
end PaperI.FullParentCore
