import Corridor
import PaperILean.CommonNullCollarSeed

open Set MeasureTheory
open PaperI.BoundedCharacteristic PaperI.CommonNullAssignment

namespace PaperII.Corridor

/-- The project evaluates `F (a,τ)` at elapsed time. Paper II uses the final height `z`. -/
def atHeight (F : Plane → ℝ → ℝ) (z τ a : ℝ) : ℝ := F (a, τ) (z - τ)

section ProjectFlow

variable {E : Set Plane} {F : Plane → ℝ → ℝ} {d : Plane → ℝ} {γ : ℝ → ℝ} {z₀ z K₀ h : ℝ}
    (hflow : ∀ τ ∈ uIcc z₀ z, F (γ τ, τ) 0 = γ τ ∧
      DirectedSolution E d τ 1 (min 0 (z - τ)) (max 0 (z - τ)) (F (γ τ, τ)))
    (hjac : JacobianOnContained E (atHeight F) γ z₀ z K₀)
    (hγ : ContinuousOn γ (uIcc z₀ z)) (hd : ContinuousOn d E)
    (hrate : ∀ τ ∈ uIcc z₀ z, |transverseResidual γ d τ| ≤ h)

include hflow hγ hd hrate

/-- A normalized contained solution supplies whole-segment containment. The rate cap
and continuity along the midline imply ordinary interval integrability of the residual. -/
theorem contained_seed_data :
    (∀ τ ∈ uIcc z₀ z, SegmentIn E (atHeight F) z τ (γ τ)) ∧
    IntervalIntegrable (transverseResidual γ d) volume z₀ z := by
  have hseg (τ : ℝ) (hτ : τ ∈ uIcc z₀ z) : SegmentIn E (atHeight F) z τ (γ τ) := by
    intro s hs
    have ht : s - τ ∈ uIcc 0 (z - τ) := by
      rw [mem_uIcc] at hs ⊢
      rcases hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl ⟨sub_nonneg.mpr h₁, sub_le_sub_right h₂ τ⟩
      · exact Or.inr ⟨sub_le_sub_right h₁ τ, sub_nonpos.mpr h₂⟩
    have he : τ + 1 * (s - τ) = s := by ring
    simpa only [directedPoint, he, atHeight] using ((hflow τ hτ).2 _ ht).1
  have hseed : MapsTo (fun τ => (γ τ, τ)) (uIcc z₀ z) E := by
    intro τ hτ
    simpa only [atHeight, sub_self, (hflow τ hτ).1] using hseg τ hτ τ left_mem_uIcc
  have hfield : ContinuousOn (fun τ => d (γ τ, τ)) (uIcc z₀ z) :=
    hd.comp (hγ.prodMk continuous_id.continuousOn) hseed
  have hα : IntervalIntegrable (transverseResidual γ d) volume z₀ z := by
    apply (intervalIntegrable_const (c := h)).mono_fun'
    · exact (measurable_deriv γ).aestronglyMeasurable.sub
        ((hfield.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_uIoc (a := z₀) (b := z))] with τ hτ
      exact (Real.norm_eq_abs _).le.trans (hrate τ (uIoc_subset_uIcc hτ))
  exact ⟨hseg, hα⟩

include hjac

/-- Paper II(i) on already contained segments, using the ordinary integral identity of line 4431. -/
theorem comparison_in_project
    (hvariation : let α := transverseResidual γ d
      let J := seedJacobian (atHeight F) γ z
      IntervalIntegrable (fun τ => J τ * α τ) volume z₀ z ∧
      γ z - atHeight F z z₀ (γ z₀) = ∫ τ in z₀..z, J τ * α τ) :
    |atHeight F z z₀ (γ z₀) - γ z| ≤ K₀ * flux (transverseResidual γ d) (min z z₀) (max z z₀) := by
  obtain ⟨hseg, hi⟩ := contained_seed_data hflow hγ hd hrate
  exact comparison_of_variation hseg hjac hi hvariation.1 hvariation.2

/-- The same conclusion from the differential identity along the moving seed. Both integrability
statements and the integrated variation identity are derived in this version. -/
theorem comparison_in_project_of_derivative
    (hc : ContinuousOn (fun τ => atHeight F z τ (γ τ)) (uIcc z₀ z))
    (htransport : ∀ τ ∈ Ioo (min z₀ z) (max z₀ z),
      HasDerivAt (fun s => atHeight F z s (γ s))
        (seedJacobian (atHeight F) γ z τ * transverseResidual γ d τ) τ) :
    |atHeight F z z₀ (γ z₀) - γ z| ≤ K₀ * flux (transverseResidual γ d) (min z z₀) (max z z₀) := by
  obtain ⟨hseg, hi⟩ := contained_seed_data hflow hγ hd hrate
  obtain ⟨hweighted, hvar⟩ := variation_of_seed_derivative hc hi (hjac.bound hseg) htransport
  have hend : atHeight F z z (γ z) = γ z := by simpa [atHeight] using (hflow z right_mem_uIcc).1
  exact comparison_of_variation hseg hjac hi hweighted (by simpa only [hend] using hvar)

end ProjectFlow

end PaperII.Corridor
