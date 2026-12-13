import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic

open Set MeasureTheory

namespace ShellStopBoundaryChecks

private noncomputable def lengths (n : ℕ) (x : Bool) : ℝ :=
  (if x then 2 else 1) / (2 : ℝ)^n

/-- The uniform bound on the two-point obstruction holds at every index. -/
theorem lengths_bound (n : ℕ) (x : Bool) : lengths n x ≤ 2 / (2 : ℝ)^n := by
  cases x
  · apply div_le_div_of_nonneg_right _ (by positivity)
    norm_num
  · exact le_rfl

/-- No measurable first-hit map exists on this space despite the geometric bound. -/
theorem no_measurable_first_hit (stop : Bool → ℕ)
    (hit : ∀ x, lengths (stop x) x ≤ 1)
    (earlier : ∀ x j, j < stop x → 1 < lengths j x) :
    ¬ @Measurable Bool ℕ ⊥ inferInstance stop := by
  intro hm
  have hf : stop false = 0 := by
    by_contra h
    have hh := earlier false 0 (Nat.pos_of_ne_zero h)
    norm_num [lengths] at hh
  have ht : stop true ≠ 0 := by
    intro h
    have hh := hit true
    rw [h] at hh
    norm_num [lengths] at hh
  have he : MeasurableSet[⊥] (stop ⁻¹' {0}) := hm (measurableSet_singleton 0)
  rcases MeasurableSpace.measurableSet_bot_iff.mp he with hempty | huniv
  · have hmem : false ∈ stop ⁻¹' ({0} : Set ℕ) := hf
    rw [hempty] at hmem
    exact hmem
  · have hmem : true ∈ stop ⁻¹' ({0} : Set ℕ) := by rw [huniv]; exact mem_univ _
    exact ht hmem

#print axioms lengths_bound
#print axioms no_measurable_first_hit

end ShellStopBoundaryChecks
