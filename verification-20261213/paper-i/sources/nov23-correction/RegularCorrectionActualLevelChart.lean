import RegularCorrectionDerivative
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Implicit

/-! At each retained pivot, the literal five-output level is locally a
one-dimensional graph in the orbit variables, independently of absolute shear. -/

noncomputable section
namespace PaperI.RegularCorrectionActualLevelChart

open RegularCorrectionDerivative
open RegularSectionDifferential

/-- Near an actual corrected frame with a five-column pivot, a partial
homeomorphism straightens the orbit output to the first five coordinates.
In particular each retained level is locally contained in a line chart. -/
theorem exists_actual_five_output_level_chart {k : ℕ} (S : AugmentedState k)
    (rows : Fin 5 → AugmentedCoordinateIndex k) (columns : Fin 5 → Fin 6)
    (g : Fin 6 → ℝ)
    (hdet : ((augmentedOrbitMatrix k (augmentedPullback S g)).submatrix rows columns).det ≠ 0) :
    ∃ e : PartialHomeomorph (Fin 6 → ℝ) ((Fin 5 → ℝ) × ℝ),
      g ∈ e.source ∧ ∀ x : Fin 6 → ℝ, (e x).1 = orbitOutputMap S rows x := by
  let f := orbitOutputMap S rows
  let df := fderiv ℝ f g
  have hf : HasStrictFDerivAt f df g :=
    (contDiff_orbitOutputMap S rows).hasStrictFDerivAt (by simp)
  have hsurj : Function.Surjective df := orbitOutputMap_fderiv_surjective S rows columns g hdet
  have hrange : (LinearMap.range df.toLinearMap) = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hdim : Module.finrank ℝ (LinearMap.ker df.toLinearMap) = 1 := by
    have h := df.toLinearMap.finrank_range_add_finrank_ker
    change Module.finrank ℝ (LinearMap.range df.toLinearMap) + Module.finrank ℝ (LinearMap.ker df.toLinearMap) = _ at h
    rw [hrange] at h
    simp only [finrank_top, Module.finrank_pi, Fintype.card_fin] at h
    omega
  let eK : (LinearMap.ker df.toLinearMap) ≃L[ℝ] ℝ :=
    (LinearEquiv.ofFinrankEq _ _ (hdim.trans (Module.finrank_self ℝ).symm)).toContinuousLinearEquiv
  let e' := hf.implicitToPartialHomeomorph f df hrange
  let e'' := ((ContinuousLinearEquiv.refl ℝ (Fin 5 → ℝ)).prod eK).toHomeomorph.toPartialHomeomorph
  refine ⟨e'.trans e'', ?_, ?_⟩
  · simpa [e''] using hf.mem_implicitToPartialHomeomorph_source hrange
  · intro x
    exact hf.implicitToPartialHomeomorph_fst hrange x

#print axioms exists_actual_five_output_level_chart

end PaperI.RegularCorrectionActualLevelChart
