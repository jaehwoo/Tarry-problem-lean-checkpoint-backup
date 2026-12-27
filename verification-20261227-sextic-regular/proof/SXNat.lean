import SXData
import SXVNat

/-! Use the same scaled natural-number recurrence for the residual certificates. -/
namespace PaperII.SRChart
open PaperI
open PaperII.SVChart (unscale inputIndex treeEntry atZeroInt nEntry nEntry_eq)

def nState (m : Model) (i : Fin (sampleCount m)) : Fin 6 → ℕ :=
  let t := i.val
  match m with
  | .Mf => ![6*t,0,0,0,0,6*t]
  | .Pf => ![0,6*t,3*t^2,0,0,6*t]
  | .Cf => ![6*t,3*t^2,t^3,6*t,3*t^2,6*t]
  | .Pa => ![12*t,0,6*t^2,0,6*t,0]
  | .Me => ![0,6*t,0,0,6*t,0]
  | .Le => ![6*t,3*t^2,3*t^2,6*t,6*t,0]
  | .Ce => ![6*t,3*t^2,t^3,6*t,3*t^2,6*t]
  | .Md => ![0,0,6*t,6*t,3*t^2,6*t]
  | .Cd => ![6*t,3*t^2,t^3,6*t,3*t^2,6*t]

theorem nState_eq (m : Model) :
    ∀ i : Fin (sampleCount m), unscale (nState m i) = modelStatesQ m i := by
  cases m <;> decide +kernel

def nMatrix (m : Model) (i j : Fin 83) : ℤ :=
  nEntry (nState m (literalRows m i).1) (literalRows m i).2 (inputIndex j)

theorem nMatrix_eq (m : Model) (i j : Fin 83) :
    atZeroInt (nMatrix m i j) = treeMatrix m i j := by
  unfold nMatrix treeMatrix
  rw [nEntry_eq,nState_eq]

#print axioms nState_eq
#print axioms nMatrix_eq
end PaperII.SRChart
