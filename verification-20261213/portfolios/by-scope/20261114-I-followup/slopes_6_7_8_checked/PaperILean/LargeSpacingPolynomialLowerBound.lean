import PaperILean.LargeSpacingRootGrid
import PaperILean.PolynomialRootSeparationValue
import Mathlib.Data.Finset.Lattice.Fold

namespace PaperI

/-- Fixed I2413, the complete analytic large-spacing case. The saved geometric
grid witness and the proved uniform off-root value bound are applied to the
same fixed positive radius. The value constant precedes x and delta. -/
theorem large_spacing_polynomial_lower_bound_stage
    (p : Polynomial ℝ) (hp : p ≠ 0) (hp0 : p.eval 0 ≠ 0)
    (a rho eta : ℝ) (ha : 0 < a) (hrho : 0 < rho) (heta : 0 < eta) :
    ∃ c : ℝ, 0 < c ∧ ∀ x delta : ℝ, rho ≤ a * |delta| →
      (∃ t ∈ LargeSpacingRootGrid.grid p.natDegree a,
        c ≤ |p.eval (x + t * delta)|) ∧
      c ≤ (LargeSpacingRootGrid.grid p.natDegree a).sup'
        ⟨0, LargeSpacingRootGrid.zero_mem_grid p.natDegree a⟩
        (fun t => |p.eval (x + t * delta)|) := by
  classical
  have hε := LargeSpacingRootGrid.radius_pos p.natDegree rho eta hrho heta
  obtain ⟨c, hc, hvalue⟩ := PolynomialRootSeparation.uniform_away_from_roots
    p hp (LargeSpacingRootGrid.radius p.natDegree rho eta) hε
  refine ⟨c, hc, ?_⟩
  intro x delta hlarge
  obtain ⟨_, _, _, _, _, _, t, ht, hdist⟩ :=
    LargeSpacingRootGrid.large_spacing_root_grid_exclusion_stage
      p hp hp0 a rho eta x delta ha hrho heta hlarge
  have hsample : c ≤ |p.eval (x + t * delta)| := hvalue (x + t * delta) hdist
  exact ⟨⟨t, ht, hsample⟩,
    Finset.le_sup'_of_le (fun s => |p.eval (x + s * delta)|) ht hsample⟩

end PaperI
