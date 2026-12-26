import IncMoment

/-! II5158. Countable coefficient events are replaced by measurable
supersets of the same outer volume before using Tonelli. Only finite
initial sums of the dyadic costs need to be controlled. -/
noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PaperII.Anchors

theorem envelope {X τ : Type} [MeasurableSpace X] [Countable τ] (μ : Measure X)
    (E : τ → Set X) (w u : τ → ℝ) (H B : ℝ)
    (hw : ∀ t, 0 ≤ w t) (hu : ∀ t, 0 ≤ u t) (hH : 0 ≤ H)
    (hv : ∀ t, μ (E t) ≤ ENNReal.ofReal (H * u t))
    (hb : ∀ I : Finset τ, ∑ t ∈ I, w t * u t ≤ B) :
    ∃ f : X → ℝ≥0∞, Measurable f ∧ (∀ t, ∀ x ∈ E t, ENNReal.ofReal (w t) ≤ f x) ∧
      (∫⁻ x, f x ∂μ) ≤ ENNReal.ofReal (H * B) := by
  choose T hsub hm heq using fun t => exists_measurable_superset μ (E t)
  let g (t : τ) := (T t).indicator (fun _ => ENNReal.ofReal (w t))
  have hg (t : τ) : Measurable (g t) := measurable_const.indicator (hm t)
  refine ⟨fun x => ∑' t, g t x, Measurable.ennreal_tsum hg, ?_, ?_⟩
  · intro t x hx
    exact le_trans (by simp [g,hsub t hx] : ENNReal.ofReal (w t) ≤ g t x)
      (ENNReal.le_tsum (f := fun i => g i x) t)
  · rw [lintegral_tsum (fun t => (hg t).aemeasurable), ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun I => ?_
    have hcost := mul_le_mul_of_nonneg_left (hb I) hH
    rw [Finset.mul_sum] at hcost
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal hcost)
    rw [ENNReal.ofReal_sum_of_nonneg (fun t _ => mul_nonneg hH (mul_nonneg (hw t) (hu t)))]
    refine Finset.sum_le_sum fun t _ => ?_
    unfold g
    rw [lintegral_indicator_const (hm t),heq t,mul_left_comm H (w t),
      ENNReal.ofReal_mul (hw t)]
    exact mul_le_mul_left' (hv t) _

#print axioms envelope
end PaperII.Anchors
