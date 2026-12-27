import SXPackDigits
import SXNat

/-! Both the D chart and the residual chart use the sextic digit
extraction with a common per-entry denominator 6⁶. -/

namespace PaperII.SVChart
open PaperII.SVChart.Pack

theorem nState_bounds (m : Model) : ∀ j : Fin (sampleCount m), ∀ i, nState m j i ≤ 100 := by
  cases m <;> decide +kernel

def packedMatrix (m : Model) (i j : Fin 83) : ℤ :=
  packedEntry (nState m (literalRows m i).1) (literalRows m i).2 (inputIndex j)

theorem packedMatrix_eq (m : Model) (i j : Fin 83) :
    packedMatrix m i j = nMatrix m i j := by
  unfold packedMatrix nMatrix
  rw [packedEntry_eq _ _ _ (nState_bounds _ _)]

#print axioms nState_bounds
#print axioms packedMatrix_eq
end PaperII.SVChart

namespace PaperII.SRChart
open PaperII.SVChart.Pack
open PaperII.SVChart (inputIndex)

theorem nState_bounds (m : Model) : ∀ j : Fin (sampleCount m), ∀ i, nState m j i ≤ 100 := by
  cases m <;> decide +kernel

def packedMatrix (m : Model) (i j : Fin 83) : ℤ :=
  packedEntry (nState m (literalRows m i).1) (literalRows m i).2 (inputIndex j)

theorem packedMatrix_eq (m : Model) (i j : Fin 83) :
    packedMatrix m i j = nMatrix m i j := by
  unfold packedMatrix nMatrix
  rw [packedEntry_eq _ _ _ (nState_bounds _ _)]

#print axioms nState_bounds
#print axioms packedMatrix_eq
end PaperII.SRChart
