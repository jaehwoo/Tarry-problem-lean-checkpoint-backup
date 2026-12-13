import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Filter Set

namespace PaperI.RootNeighborhood

theorem geometric_radius (p : Polynomial ℝ) (hp : p ≠ 0)
    (hp0 : p.eval 0 ≠ 0) (η : ℝ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ η ∧
      (∀ r : ℝ, p.eval r = 0 → 4 * ε ≤ |r|) ∧
      (∀ r s : ℝ, p.eval r = 0 → p.eval s = 0 → r ≠ s → 4 * ε ≤ |r-s|) := by
  classical
  let S : Finset ℝ := insert 0 p.roots.toFinset
  let D : Finset ℝ := insert 1 (((S.product S).filter fun z => z.1 ≠ z.2).image
    fun z => |z.1 - z.2|)
  have hD : D.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  have hm : 0 < D.min' hD := by
    apply (Finset.lt_min'_iff _ _).2
    intro y hy
    rcases Finset.mem_insert.mp hy with hy | hy
    · simp [hy]
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hz).2)
  let ε := min η (D.min' hD / 4)
  have hε : 0 < ε := lt_min hη (by positivity)
  have hbound : ∀ r s : ℝ, r ∈ S → s ∈ S → r ≠ s → 4 * ε ≤ |r-s| := by
    intro r s hr hs hne
    have hmem : |r-s| ∈ D := Finset.mem_insert_of_mem <| Finset.mem_image.mpr
      ⟨(r,s), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr,hs⟩,hne⟩,rfl⟩
    have hmin := D.min'_le |r-s| hmem
    have hεle : ε ≤ D.min' hD / 4 := min_le_right _ _
    linarith
  have hrmem : ∀ r : ℝ, p.eval r = 0 → r ∈ S := by
    intro r hr
    exact Finset.mem_insert_of_mem <| Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hr)
  refine ⟨ε,hε,min_le_left _ _,?_,?_⟩
  · intro r hr
    have hne : r ≠ 0 := by intro h; subst r; exact hp0 hr
    simpa using hbound r 0 (hrmem r hr) (Finset.mem_insert_self _ _) hne
  · intro r s hr hs hne
    exact hbound r s (hrmem r hr) (hrmem s hs) hne

theorem off_roots_positive_lower_bound (p : Polynomial ℝ) (hp : p ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, (∀ r : ℝ, p.eval r = 0 → ε ≤ |x-r|) →
      c ≤ |p.eval x| := by
  let A : Set ℝ := {x | ∀ r : ℝ, p.eval r = 0 → ε ≤ |x-r|}
  have hclosed : IsClosed A := by
    simp only [A,Set.setOf_forall]
    exact isClosed_iInter fun r => isClosed_iInter fun _ =>
      isClosed_le continuous_const ((continuous_id.sub continuous_const).abs)
  by_cases hd : 0 < p.degree
  · by_cases hA : A.Nonempty
    · obtain ⟨x₀,hx₀⟩ := hA
      have hlim : Tendsto (fun x : ℝ => ‖p.eval x‖) (cocompact ℝ) atTop :=
        p.tendsto_norm_atTop hd tendsto_norm_cocompact_atTop
      have hevent : ∀ᶠ x in cocompact ℝ ⊓ 𝓟 A, ‖p.eval x₀‖ ≤ ‖p.eval x‖ :=
        (hlim.eventually (eventually_ge_atTop _)).filter_mono inf_le_left
      obtain ⟨z,hz,hmin⟩ := p.continuous.norm.continuousOn.exists_isMinOn' hclosed hx₀ hevent
      have hpz : p.eval z ≠ 0 := by
        intro hz0
        have hbad := hz z hz0
        simp only [sub_self,abs_zero] at hbad
        linarith
      refine ⟨‖p.eval z‖, norm_pos_iff.mpr hpz, ?_⟩
      intro x hx
      simpa only [Real.norm_eq_abs] using hmin hx
    · refine ⟨1,by norm_num,?_⟩
      intro x hx
      exact False.elim (hA ⟨x,hx⟩)
  · have hconst : p = Polynomial.C (p.coeff 0) :=
      Polynomial.eq_C_of_degree_le_zero (le_of_not_gt hd)
    have hcoeff : p.coeff 0 ≠ 0 := by
      intro h
      apply hp
      rw [hconst,h,Polynomial.C_0]
    refine ⟨|p.coeff 0|,abs_pos.mpr hcoeff,?_⟩
    intro x _
    rw [hconst,Polynomial.eval_C]
    simp only [Polynomial.coeff_C_zero]
    exact le_rfl

theorem zero_sample_power_bound (p : Polynomial ℝ) (ε c x δ H : ℝ) (μ : ℕ)
    (hc : 0 ≤ c) (hH : 1 ≤ H)
    (hbound : ∀ y : ℝ, (∀ r : ℝ, p.eval r = 0 → ε ≤ |y-r|) → c ≤ |p.eval y|)
    (hx : ∀ r : ℝ, p.eval r = 0 → ε ≤ |x-r|) :
    c * H ^ (-(μ : ℤ)) ≤ |p.eval (x + 0 * δ)| := by
  have hpow : 1 ≤ H ^ μ := one_le_pow₀ hH
  have hinv : (H ^ μ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpow
  have hfactor : H ^ (-(μ : ℤ)) ≤ 1 := by
    simpa only [zpow_neg,zpow_natCast] using hinv
  simpa only [zero_mul,add_zero] using (mul_le_of_le_one_right hc hfactor).trans (hbound x hx)

/-- The complete first-two-sentence proof stage at I2413[0,204). -/
theorem root_neighborhood_global_lower_bound_stage (p : Polynomial ℝ) (hp : p ≠ 0)
    (hp0 : p.eval 0 ≠ 0) (η : ℝ) (hη : 0 < η) :
    ∃ ε c : ℝ, 0 < ε ∧ ε ≤ η ∧ 0 < c ∧
      (∀ r : ℝ, p.eval r = 0 → 4 * ε ≤ |r|) ∧
      (∀ r s : ℝ, p.eval r = 0 → p.eval s = 0 → r ≠ s → 4 * ε ≤ |r-s|) ∧
      (∀ r s : ℝ, p.eval r = 0 → p.eval s = 0 → r ≠ s →
        Disjoint (Metric.ball r ε) (Metric.ball s ε)) ∧
      (∀ r x : ℝ, p.eval r = 0 → x ∈ Metric.ball r ε → ε ≤ |x|) ∧
      (∀ x : ℝ, (∀ r : ℝ, p.eval r = 0 → ε ≤ |x-r|) → c ≤ |p.eval x|) ∧
      (∀ x δ H : ℝ, ∀ μ : ℕ, 1 ≤ H →
        (∀ r : ℝ, p.eval r = 0 → ε ≤ |x-r|) →
        c * H ^ (-(μ : ℤ)) ≤ |p.eval (x + 0 * δ)|) := by
  obtain ⟨ε,hε,hεη,hr0,hsep⟩ := geometric_radius p hp hp0 η hη
  obtain ⟨c,hc,hbound⟩ := off_roots_positive_lower_bound p hp ε hε
  refine ⟨ε,c,hε,hεη,hc,hr0,hsep,?_,?_,hbound,?_⟩
  · intro r s hr hs hne
    apply Set.disjoint_left.mpr
    intro x hxr hxs
    rw [Metric.mem_ball,Real.dist_eq] at hxr hxs
    have htriangle := abs_sub_le r x s
    rw [abs_sub_comm r x] at htriangle
    have hs' := hsep r s hr hs hne
    linarith
  · intro r x hr hx
    rw [Metric.mem_ball,Real.dist_eq] at hx
    have htriangle := abs_sub_le r x 0
    rw [sub_zero,sub_zero,abs_sub_comm r x] at htriangle
    have hr' := hr0 r hr
    linarith
  · intro x δ H μ hH hx
    exact zero_sample_power_bound p ε c x δ H μ hc.le hH hbound hx

end PaperI.RootNeighborhood
