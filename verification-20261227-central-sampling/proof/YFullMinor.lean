import AStable

/-! II1037. Unrestricted affine samples in the original monomial basis.
Keep all nine linear entries and all three translation entries. -/
noncomputable section
open PaperI PaperII.AChart
open PaperII.DChart (inputEquiv continuous_det_function exists_uniform_inverse_power)
open PaperI.SamplingScaling
namespace PaperII.YChart.Swap

attribute [local instance] PaperII.DChart.instDecidableEqMonomialIndex_dSampleData

def fullMinor (m : Model) (L : Fin m.m → Fin 3 → Fin 3 → ℝ) (b : Fin m.m → Fin 3 → ℝ) :
    Matrix (Fin 34) (Fin 34) ℝ :=
  fun i j => entry 4 (b (literalRows m i).1) (L (literalRows m i).1)
    (literalRows m i).2 (inputEquiv j)

def FullClose (m : Model) (ε : ℝ) (L : Fin m.m → Fin 3 → Fin 3 → ℝ) (b : Fin m.m → Fin 3 → ℝ) :=
  (∀ t i j, |L t i j - sourceLinear (modelStates m t) i j| ≤ ε) ∧
  (∀ t i, |b t i - sourceShift (modelStates m t) i| ≤ ε)

theorem full_restrict (m : Model) (h : Fin m.m → Fin 6 → ℝ) :
    fullMinor m (fun t => sourceLinear (h t)) (fun t => sourceShift (h t)) =
      minorMatrix m h := by
  funext i j
  rfl

theorem full_center (m : Model) :
    |(fullMinor m (fun t => sourceLinear (modelStates m t))
      (fun t => sourceShift (modelStates m t))).det| = expected m := by
  rw [full_restrict]
  exact exact_table m

#print axioms full_restrict
#print axioms full_center
end PaperII.YChart.Swap
