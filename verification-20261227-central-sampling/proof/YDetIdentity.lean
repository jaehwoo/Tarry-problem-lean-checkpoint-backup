import YBlock
import YFullMinor
noncomputable section
open PaperI PaperI.OriginalNets PaperI.FixedNetCoefficientStage
open scoped Classical
namespace PaperII.YChart.Swap
attribute [local instance] PaperII.DChart.instDecidableEqMonomialIndex_dSampleData
open PaperI.OriginalSamplingComparisons
open PaperII.AChart
open PaperII.DChart (inputEquiv)
attribute [local irreducible] inputEquiv literalRows modelStatesQ

def swappedMinor (m : Model) (g : Fin m.m → Gp) (r₀ : ℝ) (r : Fin m.m → ℝ) :=
  fullMinor m (fun t => fullLinear r₀ (r t) (g t)) (fun t => fullShift r₀ (g t))

theorem det_identity (m : Model) (g : Fin m.m → Gp) (r₀ : ℝ) (r : Fin m.m → ℝ) :
    LinearMap.det (takeRows (fun t => transformed r₀ (r t) (g t)) (selected m)) =
      (swappedMinor m g r₀ r).det := by
  rw [← LinearMap.det_toMatrix', ← Matrix.det_submatrix_equiv_self inputEquiv]
  apply congrArg Matrix.det
  funext i j
  rw [Matrix.submatrix_apply,LinearMap.toMatrix'_apply]
  change transformed r₀ (r (selected m (inputEquiv i)).1)
    (g (selected m (inputEquiv i)).1) (fun k => if k = inputEquiv j then (1:ℝ) else 0)
    (selected m (inputEquiv i)).2 = SamplingScaling.entry 4 _ _ _ _
  have hsel : selected m (inputEquiv i) = literalRows m i := by
    unfold selected
    rw [Equiv.symm_apply_apply]
  rw [hsel,SamplingScaling.entry_eq_coefficientMap]
  have hsingle : (fun k => if k = inputEquiv j then (1:ℝ) else 0) =
      Pi.single (inputEquiv j) 1 := by
    funext k
    simp only [Pi.single_apply]
  rw [hsingle]
  rfl

#print axioms det_identity
end PaperII.YChart.Swap
