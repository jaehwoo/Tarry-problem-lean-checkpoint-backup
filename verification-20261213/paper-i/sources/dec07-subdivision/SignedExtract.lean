import ClockTail
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace PaperI.RegularIntrinsicPrimitive
open RegularIntervalPreparation

/-- Normalize the signed intrinsic clock at the left endpoint. Its defining density
is extended by zero off the open arc, so no endpoint value or limiting tangent is used. -/
def primitive (a b : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ r in a..s, (Ioo a b).indicator f r

/-- A nonvanishing bounded continuous density has a continuous signed clock on the
closed interval with the indicated interior derivative. The absolute change on each
closed subinterval equals the integral of the absolute density on its open interior. -/
theorem signed_primitive {a b C : ℝ} (f : ℝ → ℝ) (hc : ContinuousOn f (Ioo a b))
    (hn : ∀ s ∈ Ioo a b, f s ≠ 0) (hb : ∀ s ∈ Ioo a b, |f s| ≤ C) :
    Continuous (primitive a b f) ∧ primitive a b f a = 0 ∧
    (∀ s ∈ Ioo a b, HasDerivAt (primitive a b f) (f s) s) ∧
    ((∀ s ∈ Ioo a b, 0 < f s) ∧ StrictMonoOn (primitive a b f) (Icc a b) ∨
     (∀ s ∈ Ioo a b, f s < 0) ∧ StrictAntiOn (primitive a b f) (Icc a b)) ∧
    ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      |primitive a b f v - primitive a b f u| = ∫ r in Ioo u v, |f r| := by
  let F := (Ioo a b).indicator f
  let T := primitive a b f
  have hint : IntegrableOn f (Ioo a b) := by
    have hC : IntegrableOn (fun _ : ℝ => C) (Ioo a b) :=
      integrableOn_const.mpr (Or.inr measure_Ioo_lt_top)
    apply Integrable.mono' hC (hc.aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := a) (b := b))]
      with r hr using hb r hr
  have hF : Integrable F := hint.integrable_indicator measurableSet_Ioo
  have hTc : Continuous T := intervalIntegral.continuous_primitive (fun _ _ => hF.intervalIntegrable) a
  have hD (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt T (f s) s := by
    have he : F =ᶠ[𝓝 s] f := Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) (fun t ht => indicator_of_mem ht _)
    rw [← he.self_of_nhds]
    exact intervalIntegral.integral_hasDerivAt_right hF.intervalIntegrable
      hF.aestronglyMeasurable.stronglyMeasurableAtFilter
      ((hc.continuousAt (isOpen_Ioo.mem_nhds hs)).congr_of_eventuallyEq he)
  have hsign : (∀ s ∈ Ioo a b, 0 < f s) ∨ ∀ s ∈ Ioo a b, f s < 0 := by
    by_cases h : ∀ s ∈ Ioo a b, 0 < f s
    · exact Or.inl h
    · push_neg at h
      obtain ⟨s,hs,hs'⟩ := h
      right
      intro t ht
      apply lt_of_not_ge
      intro ht'
      obtain ⟨u,hu,he⟩ := isPreconnected_Ioo.intermediate_value hs ht hc ⟨hs',ht'⟩
      exact hn u hu he
  have orient : ((∀ s ∈ Ioo a b, 0 < f s) ∧ StrictMonoOn T (Icc a b)) ∨
      ((∀ s ∈ Ioo a b, f s < 0) ∧ StrictAntiOn T (Icc a b)) := by
    rcases hsign with h | h
    · refine Or.inl ⟨h, strictMonoOn_of_deriv_pos (convex_Icc a b) hTc.continuousOn ?_⟩
      intro s hs
      rw [interior_Icc] at hs
      rw [(hD s hs).deriv]
      exact h s hs
    · refine Or.inr ⟨h, strictAntiOn_of_deriv_neg (convex_Icc a b) hTc.continuousOn ?_⟩
      intro s hs
      rw [interior_Icc] at hs
      rw [(hD s hs).deriv]
      exact h s hs
  refine ⟨hTc, by simp [primitive], hD, orient, ?_⟩
  intro u v hau huv hvb
  have hsub : Ioo u v ⊆ Ioo a b := Ioo_subset_Ioo hau hvb
  have heq : T v - T u = ∫ r in Ioo u v, f r := by
    change ((∫ r in a..v, F r) - ∫ r in a..u, F r) = _
    rw [intervalIntegral.integral_interval_sub_left hF.intervalIntegrable hF.intervalIntegrable,
      intervalIntegral.integral_of_le huv, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo (fun r hr => indicator_of_mem (hsub hr) _)
  have hu : u ∈ Icc a b := ⟨hau, huv.trans hvb⟩
  have hv : v ∈ Icc a b := ⟨hau.trans huv, hvb⟩
  change |T v - T u| = _
  rcases orient with ⟨h,hmono⟩ | ⟨h,hanti⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr (hmono.monotoneOn hu hv huv)), heq]
    exact setIntegral_congr_fun measurableSet_Ioo (fun r hr => (abs_of_pos (h r (hsub hr))).symm)
  · rw [abs_of_nonpos (sub_nonpos.mpr (hanti.antitoneOn hu hv huv)), heq, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioo (fun r hr => (abs_of_neg (h r (hsub hr))).symm)
#print axioms signed_primitive
end PaperI.RegularIntrinsicPrimitive
