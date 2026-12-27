import YRight

/-! II1039. Two-sided comparison of the complete sampled quadratic forms.
The common anchor acts on the input and is kept separate from right changes. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.FixedNetCoefficientStage
open scoped Classical
namespace PaperII.YChart.Swap
attribute [local instance] PaperII.DChart.instDecidableEqMonomialIndex_dSampleData
open PaperI.OriginalSamplingComparisons

def transformed (r₀ r : ℝ) (g : Gp) : Op :=
  affineCoefficientMap 4 (fullShift r₀ g) (fullLinear r₀ r g)

theorem transformed_eq (r₀ r : ℝ) (g : Gp) :
    transformed r₀ r g = (rightOp r).comp ((upperOp g).comp (leftOp r₀)) :=
  LinearMap.ext (full_factor r₀ r g)

def energy {m : ℕ} (p : Fin m → Op) (F : CoefficientSpace 4) :=
    ∑ i, coefficientEuclideanNorm (p i F)^2

theorem single_column {ι : Type} [Fintype ι] [DecidableEq ι] (j : ι) :
    coordinateL2Norm (fun i => if i = j then (1:ℝ) else 0) = 1 := by
  simp [coordinateL2Norm,ite_pow]

theorem unit_column (j : Index) :
    coefficientEuclideanNorm (fun i => if i = j then 1 else 0 : CoefficientSpace 4) = 1 :=
  single_column j

theorem right_entries {r D : ℝ}
    (h : ∀ F, coefficientEuclideanNorm (rightOp r F) ≤ D * coefficientEuclideanNorm F)
    (i j : Index) : |LinearMap.toMatrix' (rightOp r) i j| ≤ D := by
  let v : CoefficientSpace 4 := fun a => if a = j then 1 else 0
  have ht := h v
  have hu : coefficientEuclideanNorm v = 1 := unit_column j
  rw [hu,mul_one] at ht
  rw [LinearMap.toMatrix'_apply]
  have he : |rightOp r v i| ≤ coefficientEuclideanNorm (rightOp r v) :=
    SampleMinorVolume.abs_le_coordinateL2Norm (rightOp r v) i
  exact he.trans ht

#print axioms transformed_eq
#print axioms single_column
#print axioms unit_column
#print axioms right_entries
end PaperII.YChart.Swap
