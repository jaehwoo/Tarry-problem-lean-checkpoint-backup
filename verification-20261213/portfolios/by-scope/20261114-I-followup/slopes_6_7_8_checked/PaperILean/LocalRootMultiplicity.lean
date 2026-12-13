import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace PaperI.FiniteRootSampling

private theorem root_factor_lower_bound_at (p : Polynomial ℝ) (hp : p ≠ 0)
    (μ : ℕ) (r : ℝ) (_hr : p.eval r = 0) (hm : p.rootMultiplicity r ≤ μ) :
    ∃ L b : ℝ, 0 < L ∧ L ≤ 1 ∧ 0 < b ∧
      ∀ y : ℝ, |y-r| ≤ L → b * |y-r| ^ μ ≤ |p.eval y| := by
  classical
  let q : Polynomial ℝ := p /ₘ (Polynomial.X - Polynomial.C r) ^ p.rootMultiplicity r
  have hqr : q.eval r ≠ 0 :=
    Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero r hp
  have hqrpos : 0 < |q.eval r| := abs_pos.mpr hqr
  have hcontinuous : ContinuousAt (fun y : ℝ => |q.eval y|) r := by
    simpa only [Real.norm_eq_abs] using q.continuous.norm.continuousAt
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp hcontinuous
    (|q.eval r| / 2) (half_pos hqrpos)
  refine ⟨min 1 (δ / 2), |q.eval r| / 2,
    lt_min zero_lt_one (half_pos hδ), min_le_left _ _, half_pos hqrpos, ?_⟩
  intro y hy
  have hdist : dist y r < δ := by
    rw [Real.dist_eq]
    have hle := hy.trans (min_le_right 1 (δ / 2))
    linarith
  have hdiff : abs (|q.eval y| - |q.eval r|) < |q.eval r| / 2 := by
    simpa only [Real.dist_eq] using hclose hdist
  have hqbound : |q.eval r| / 2 ≤ |q.eval y| := by
    have h := (abs_lt.mp hdiff).1
    linarith
  have hyone : |y-r| ≤ 1 := hy.trans (min_le_left _ _)
  have hpow : |y-r| ^ μ ≤ |y-r| ^ p.rootMultiplicity r :=
    pow_le_pow_of_le_one (abs_nonneg _) hyone hm
  have heval : p.eval y = (y-r) ^ p.rootMultiplicity r * q.eval y := by
    have hfactor :
        (Polynomial.X - Polynomial.C r) ^ p.rootMultiplicity r * q = p :=
      Polynomial.pow_mul_divByMonic_rootMultiplicity_eq p r
    have h := congrArg (Polynomial.eval y) hfactor
    simpa only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] using h.symm
  rw [heval,abs_mul,abs_pow]
  calc
    |q.eval r| / 2 * |y-r| ^ μ ≤ |q.eval y| * |y-r| ^ p.rootMultiplicity r :=
      mul_le_mul hqbound hpow (pow_nonneg (abs_nonneg _) _) (abs_nonneg _)
    _ = |y-r| ^ p.rootMultiplicity r * |q.eval y| := mul_comm _ _

/-- A common local factor estimate at every actual real root of the fixed polynomial. -/
theorem uniform_root_factor_lower_bound (p : Polynomial ℝ) (hp : p ≠ 0)
    (μ : ℕ) (_hμ : 1 ≤ μ)
    (hmult : ∀ r : ℝ, p.eval r = 0 → p.rootMultiplicity r ≤ μ) :
    ∃ L b : ℝ, 0 < L ∧ L ≤ 1 ∧ 0 < b ∧
      ∀ r y : ℝ, p.eval r = 0 → |y-r| ≤ L →
        b * |y-r| ^ μ ≤ |p.eval y| := by
  classical
  have hfinite : ∀ s : Finset ℝ, (∀ r ∈ s, p.eval r = 0) →
      ∃ L b : ℝ, 0 < L ∧ L ≤ 1 ∧ 0 < b ∧
        ∀ r ∈ s, ∀ y : ℝ, |y-r| ≤ L → b * |y-r| ^ μ ≤ |p.eval y| := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨1,1,zero_lt_one,le_rfl,zero_lt_one,?_⟩
      intro r hr
      simp only [Finset.not_mem_empty] at hr
    | @insert r s hrs ih =>
      intro hroots
      have hr : p.eval r = 0 := hroots r (Finset.mem_insert_self _ _)
      obtain ⟨Lr,br,hLr,hLr1,hbr,hrlocal⟩ :=
        root_factor_lower_bound_at p hp μ r hr (hmult r hr)
      obtain ⟨Ls,bs,hLs,hLs1,hbs,hslocal⟩ := ih
        (fun z hz => hroots z (Finset.mem_insert_of_mem hz))
      refine ⟨min Lr Ls,min br bs,lt_min hLr hLs,
        (min_le_left _ _).trans hLr1,lt_min hbr hbs,?_⟩
      intro z hz y hy
      rcases Finset.mem_insert.mp hz with hz | hz
      · subst z
        exact (mul_le_mul_of_nonneg_right (min_le_left br bs)
          (pow_nonneg (abs_nonneg _) μ)).trans
            (hrlocal y (hy.trans (min_le_left Lr Ls)))
      · exact (mul_le_mul_of_nonneg_right (min_le_right br bs)
          (pow_nonneg (abs_nonneg _) μ)).trans
            (hslocal z hz y (hy.trans (min_le_right Lr Ls)))
  obtain ⟨L,b,hL,hL1,hb,hlocal⟩ := hfinite p.roots.toFinset (by
    intro r hr
    exact (Polynomial.mem_roots hp).mp (Multiset.mem_toFinset.mp hr))
  refine ⟨L,b,hL,hL1,hb,?_⟩
  intro r y hr hy
  exact hlocal r (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hr)) y hy

end PaperI.FiniteRootSampling
