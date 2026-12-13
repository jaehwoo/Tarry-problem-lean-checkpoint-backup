import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Set MeasureTheory
noncomputable section

namespace RegularIntervalPreparation

/-- The absolute clock length on a moving open remainder interval. -/
def clockTail {X : Type*} (lo hi : ℕ → X → ℝ) (speed : X × ℝ → ℝ)
    (n : ℕ) (x : X) : ℝ :=
  ∫ s in Ioo (lo n x) (hi n x), |speed (x,s)|

theorem measurable_clockTail {X : Type*} [MeasurableSpace X]
    {lo hi : ℕ → X → ℝ} {speed : X × ℝ → ℝ}
    (hl : ∀ n, Measurable (lo n)) (hr : ∀ n, Measurable (hi n))
    (hv : Measurable speed) (n : ℕ) : Measurable (clockTail lo hi speed n) := by
  classical
  let E : Set (X × ℝ) := {p | lo n p.1 < p.2 ∧ p.2 < hi n p.1}
  have hE : MeasurableSet E :=
    (measurableSet_lt ((hl n).comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd ((hr n).comp measurable_fst))
  let f := E.indicator (fun p => |speed p|)
  have hf : Measurable f := (continuous_abs.measurable.comp hv).indicator hE
  have h : Measurable (fun x : X => ∫ s : ℝ, f (x,s)) :=
    hf.stronglyMeasurable.integral_prod_right'.measurable
  convert h using 1
  funext x
  rw [clockTail, ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards [] with s
  by_cases hs : s ∈ Ioo (lo n x) (hi n x)
  · have he : (x,s) ∈ E := hs
    simp [f, hs, he]
  · have he : (x,s) ∉ E := hs
    simp [f, hs, he]

/-- Joint measurability and a pointwise bound imply integrability on each fibre interval. -/
theorem clockTail_integrableOn {X : Type*} [MeasurableSpace X] {speed : X × ℝ → ℝ}
    (hv : Measurable speed) (a b C : ℝ) (x : X)
    (hb : ∀ s ∈ Ioo a b, |speed (x,s)| ≤ C) :
    IntegrableOn (fun s => |speed (x,s)|) (Ioo a b) := by
  have hc : IntegrableOn (fun _ : ℝ => C) (Ioo a b) :=
    integrableOn_const.mpr (Or.inr measure_Ioo_lt_top)
  have hm : Measurable (fun s : ℝ => |speed (x,s)|) :=
    continuous_abs.measurable.comp (hv.comp measurable_prodMk_left)
  refine Integrable.mono' hc hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := a) (b := b))] with s hs
  simpa only [Real.norm_eq_abs, abs_abs] using hb s hs

/-- A clock of absolute speed at most C crosses an interval of width b-a in length at most (b-a)C. -/
theorem clockTail_le_width {X : Type*}
    (C : ℝ) (lo hi : ℕ → X → ℝ) (speed : X × ℝ → ℝ) (n : ℕ) (x : X)
    (hord : lo n x ≤ hi n x)
    (hint : IntegrableOn (fun s => |speed (x,s)|) (Ioo (lo n x) (hi n x)))
    (hb : ∀ s ∈ Ioo (lo n x) (hi n x), |speed (x,s)| ≤ C) :
    clockTail lo hi speed n x ≤ (hi n x - lo n x)*C := by
  have hc : IntegrableOn (fun _ : ℝ => C) (Ioo (lo n x) (hi n x)) :=
    integrableOn_const.mpr (Or.inr measure_Ioo_lt_top)
  calc
    clockTail lo hi speed n x ≤ ∫ _ in Ioo (lo n x) (hi n x), C :=
      setIntegral_mono_on hint hc measurableSet_Ioo hb
    _ = (hi n x - lo n x)*C := by
      rw [setIntegral_const, Real.volume_real_Ioo_of_le hord, smul_eq_mul]

/-- Uniform dyadic clock bound from the ordinary width and absolute speed bound. -/
theorem clockTail_le {X : Type*}
    (C L : ℝ) (hC : 0 ≤ C) (lo hi : ℕ → X → ℝ) (speed : X × ℝ → ℝ)
    (hord : ∀ n x, lo n x ≤ hi n x)
    (hw : ∀ n x, hi n x - lo n x ≤ L / (2:ℝ)^n)
    (hint : ∀ n x, IntegrableOn (fun s => |speed (x,s)|) (Ioo (lo n x) (hi n x)))
    (hb : ∀ n x s, s ∈ Ioo (lo n x) (hi n x) → |speed (x,s)| ≤ C)
    (n : ℕ) (x : X) : clockTail lo hi speed n x ≤ (C*L)/(2:ℝ)^n := by
  calc
    clockTail lo hi speed n x ≤ (hi n x - lo n x)*C :=
      clockTail_le_width C lo hi speed n x (hord n x) (hint n x) (hb n x)
    _ ≤ (L/(2:ℝ)^n)*C := mul_le_mul_of_nonneg_right (hw n x) hC
    _ = _ := by ring

#print axioms measurable_clockTail
#print axioms clockTail_integrableOn
#print axioms clockTail_le_width
#print axioms clockTail_le

end RegularIntervalPreparation
