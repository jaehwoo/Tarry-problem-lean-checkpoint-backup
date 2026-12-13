import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace.Real

namespace PaperI.PolynomialRootSeparation

/-- A nonzero real polynomial is uniformly bounded away from zero at points
separated by a fixed positive distance from every real root. -/
theorem uniform_away_from_roots (p : Polynomial ℝ) (hp : p ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ,
      (∀ r : ℝ, p.eval r = 0 → ε ≤ |x - r|) → c ≤ |p.eval x| := by
  classical
  let E : Set ℝ := {x | ∀ r : ℝ, p.eval r = 0 → ε ≤ |x - r|}
  have hclosed : IsClosed E := by
    simp only [E, Set.setOf_forall]
    exact isClosed_iInter fun r => isClosed_iInter fun _ =>
      isClosed_le continuous_const ((continuous_id.sub continuous_const).abs)
  rcases E.eq_empty_or_nonempty with hE | ⟨x₀, hx₀⟩
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x hx
    have hxE : x ∈ E := hx
    rw [hE] at hxE
    exact hxE.elim
  · by_cases hdeg : 0 < p.degree
    · have htail : Filter.Tendsto (fun x : ℝ => ‖p.eval x‖)
          (Filter.cocompact ℝ) Filter.atTop :=
        p.tendsto_norm_atTop hdeg tendsto_norm_cocompact_atTop
      obtain ⟨y, hy, hmin⟩ :=
        p.continuous.norm.continuousOn.exists_isMinOn' hclosed hx₀
          ((htail.eventually (Filter.eventually_ge_atTop ‖p.eval x₀‖)).filter_mono inf_le_left)
      have hyzero : p.eval y ≠ 0 := by
        intro hzero
        have hle : ε ≤ 0 := by simpa using hy y hzero
        exact (not_le_of_gt hε) hle
      refine ⟨‖p.eval y‖, norm_pos_iff.mpr hyzero, ?_⟩
      intro x hx
      simpa only [Real.norm_eq_abs] using hmin hx
    · have hpC : p = Polynomial.C (p.coeff 0) :=
        Polynomial.eq_C_of_degree_le_zero (le_of_not_gt hdeg)
      have hc : p.coeff 0 ≠ 0 := by
        intro hzero
        apply hp
        rw [hpC, hzero, Polynomial.C_0]
      refine ⟨|p.coeff 0|, abs_pos.mpr hc, ?_⟩
      intro x _
      have heval : p.eval x = p.coeff 0 := by
        exact (congrArg (Polynomial.eval x) hpC).trans Polynomial.eval_C
      exact le_of_eq (congrArg abs heval).symm

end PaperI.PolynomialRootSeparation
