import ProjectBridge

open Set MeasureTheory
open PaperI.BoundedCharacteristic PaperI.CommonNullAssignment

namespace PaperII.Corridor.Tests

/-- The stationary flow for `d=0`, seeded by `γ(τ)=τ`. Every elapsed-time segment is
an actual solution. Forward and equal times use the integral input, backward times the
local differential input. In this example the transported seed is `G(τ)=τ`. -/
theorem stationary_flow (z₀ z : ℝ) :
    |z₀ - z| ≤ 1 * ∫ _ in (min z z₀)..(max z z₀), |(1 : ℝ)| := by
  let F : Plane → ℝ → ℝ := fun p _ => p.1
  let d : Plane → ℝ := fun _ => 0
  have hα : transverseResidual id d = fun _ => 1 := by
    funext τ
    simp [transverseResidual, d]
  have hJ : seedJacobian (atHeight F) id z = fun _ => 1 := by
    funext τ
    exact (hasDerivAt_id τ).deriv
  have hflow (τ : ℝ) (_ : τ ∈ uIcc z₀ z) : F (id τ, τ) 0 = id τ ∧
      DirectedSolution univ d τ 1 (min 0 (z - τ)) (max 0 (z - τ)) (F (id τ, τ)) := by
    refine ⟨rfl, ?_⟩
    intro s _
    refine ⟨mem_univ _, ?_⟩
    simpa [F, d] using (hasDerivAt_const s τ).hasDerivWithinAt
  have hjac : JacobianOnContained univ (atHeight F) id z₀ z 1 :=
    fun τ _ _ => ⟨1, hasDerivAt_id τ, by simp⟩
  have hrate : ∀ τ ∈ uIcc z₀ z, |transverseResidual id d τ| ≤ 1 := by simp [hα]
  suffices hc : |atHeight F z z₀ (id z₀) - id z| ≤
      1 * flux (transverseResidual id d) (min z z₀) (max z z₀) by
    simpa only [hα, F, atHeight, flux, id_eq] using hc
  by_cases z₀ ≤ z
  · apply comparison_in_project hflow hjac continuous_id.continuousOn continuous_const.continuousOn hrate
    dsimp only
    rw [hJ, hα]
    constructor
    · simpa only [one_mul] using
        (intervalIntegrable_const (c := (1 : ℝ)) (μ := volume) (a := z₀) (b := z))
    · simp [atHeight, F]
  · apply comparison_in_project_of_derivative hflow hjac continuous_id.continuousOn continuous_const.continuousOn hrate
    · exact continuous_id.continuousOn
    · intro τ _
      rw [hJ, hα, one_mul]
      exact hasDerivAt_id τ

theorem forward_application : |(0 : ℝ) - 1| ≤ 1 * ∫ _ in (0 : ℝ)..1, |(1 : ℝ)| := by
  simpa only [min_eq_right zero_le_one, max_eq_left zero_le_one] using stationary_flow 0 1

theorem backward_application : |(1 : ℝ) - 0| ≤ 1 * ∫ _ in (0 : ℝ)..1, |(1 : ℝ)| := by
  simpa only [min_eq_left zero_le_one, max_eq_right zero_le_one] using stationary_flow 1 0

theorem coincident_application (t : ℝ) : |t - t| ≤ 0 := by
  simpa only [min_self, max_self, intervalIntegral.integral_same, mul_zero] using stationary_flow t t

end PaperII.Corridor.Tests
