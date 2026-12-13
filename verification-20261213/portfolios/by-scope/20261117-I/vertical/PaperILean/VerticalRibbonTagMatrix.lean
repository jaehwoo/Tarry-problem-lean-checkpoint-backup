import PaperILean.VerticalRibbonWeightedGraph

noncomputable section
namespace PaperI.VerticalRibbon

open MvPolynomial Matrix NullSlice StrongAtlas StrongAtlasActualConstantColumn WideRibbon
open scoped Matrix

def verticalTagMatrix (D : ℕ) (w : Bool) (p : SeedPolynomial) (e : ℝ) :
    Matrix (GraphRows w D) (GraphRows w D) ℝ :=
  match w with
  | false => verticalLowerMatrix p
  | true => verticalLowerMatrix (verticalLinearSeed e) *
      verticalWeightedNonlinearMatrix (p-verticalLinearSeed e)

theorem verticalTagMatrix_det (D : ℕ) (w : Bool) (p : SeedPolynomial) (e : ℝ) :
    (verticalTagMatrix D w p e).det=1 := by
  cases w
  · exact verticalLowerMatrix_det p
  · rw [verticalTagMatrix,Matrix.det_mul,verticalLowerMatrix_det,verticalWeightedNonlinearMatrix_det,mul_one]

theorem verticalTagMatrix_readout {J D : ℕ} (hD : 6≤D) (w : Bool) (hJ : 1≤J)
    (cs W L : ℝ) (a : SeedOrder J → ℤ) (t : ℝ) (c : Tangent → ℝ)
    (hc : ContDiffAt ℝ (2*D : ℕ) c 0) :
    let p := fixedWideSeedPolynomial cs W L a t
    let e := rounded cs W L a (.inl ()) + t*W/L
    verticalTagMatrix D w p e *ᵥ graphTaylorReadout (w:=w) (D:=D) (c ∘ verticalCoordinates p) =
      fun r => if restoreVerticalLowerRow r then spatialTaylorCoeff r.val.val.2.2 r.val.val.2.1 c
      else if w then graphTaylorReadout (c ∘ verticalTangentEquiv e) r
      else graphTaylorReadout (c ∘ verticalCoordinates p) r := by
  dsimp only
  cases w
  · exact verticalLowerMatrix_readout hD _ (fixedWideSeedPolynomial_center cs W L a t) c hc
  · let p := fixedWideSeedPolynomial cs W L a t
    let e := rounded cs W L a (.inl ()) + t*W/L
    have hu : verticalLinearSeed e + (p-verticalLinearSeed e)=p := by abel
    have h := verticalWeightedRestoration_readout hD (verticalLinearSeed e) (p-verticalLinearSeed e)
      (verticalLinearSeed_center e) (fixedSeedNonlinear_coeff hJ cs W L a t) c hc
    rw [hu,verticalLinearSeed_coordinates] at h
    exact h

end PaperI.VerticalRibbon
