import RegularShell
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

/-- All constants are fixed before the parameter x. The intervals may
come from either end. Integrability is explicit so that each integral
represents a genuine clock length. -/
theorem first_clock_tail_partition {X : Type*} [MeasurableSpace X]
    (C L : ℝ) (hC : 0 ≤ C) (lo hi : ℕ → X → ℝ) (speed : X × ℝ → ℝ)
    (hl : ∀ n, Measurable (lo n)) (hr : ∀ n, Measurable (hi n))
    (hv : Measurable speed) (hord : ∀ n x, lo n x ≤ hi n x)
    (hw : ∀ n x, hi n x - lo n x ≤ L / (2:ℝ)^n)
    (hint : ∀ n x, IntegrableOn (fun s => |speed (x,s)|) (Ioo (lo n x) (hi n x)))
    (hb : ∀ n x s, s ∈ Ioo (lo n x) (hi n x) → |speed (x,s)| ≤ C) :
    ∃ stop : X → ℕ,
      (∀ n, MeasurableSet {x | stop x = n}) ∧
      ∀ x, stop x ≤ (⌈C*L⌉₊).log2 + 1 ∧ clockTail lo hi speed (stop x) x ≤ 1 ∧
        ∀ j < stop x, 1 < clockTail lo hi speed j x := by
  classical
  let t := clockTail lo hi speed
  have hbound (n : ℕ) (x : X) : t n x ≤ (C*L)/(2:ℝ)^n := by
    have hc : IntegrableOn (fun _ : ℝ => C) (Ioo (lo n x) (hi n x)) :=
      integrableOn_const.mpr (Or.inr (lt_of_le_of_lt (measure_mono Ioo_subset_Icc_self)
        isCompact_Icc.measure_lt_top))
    calc
      t n x ≤ ∫ _ in Ioo (lo n x) (hi n x), C :=
        setIntegral_mono_on (hint n x) hc measurableSet_Ioo (hb n x)
      _ = (hi n x-lo n x)*C := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le (hord n x), smul_eq_mul]
      _ ≤ (L/(2:ℝ)^n)*C := mul_le_mul_of_nonneg_right (hw n x) hC
      _ = _ := by ring
  choose stop hN ht hprev using
    fun x => first_unit_tail (C*L) (fun n => t n x) (fun n => hbound n x)
  refine ⟨stop, ?_, fun x => ⟨hN x, ht x, hprev x⟩⟩
  intro n
  have hset : {x | stop x = n} =
      {x | t n x ≤ 1} ∩ ⋂ j : Fin n, {x | 1 < t j.val x} := by
    ext x
    simp only [mem_setOf_eq, mem_inter_iff, mem_iInter]
    constructor
    · rintro rfl
      exact ⟨ht x, fun j => hprev x j.val j.isLt⟩
    · rintro ⟨hn, hj⟩
      rcases lt_trichotomy (stop x) n with h | h | h
      · exact False.elim ((not_lt_of_ge (ht x)) (hj ⟨stop x,h⟩))
      · exact h
      · exact False.elim ((not_lt_of_ge hn) (hprev x n h))
  rw [hset]
  exact (measurableSet_le (measurable_clockTail hl hr hv n) measurable_const).inter
    (MeasurableSet.iInter fun j => measurableSet_lt measurable_const
      (measurable_clockTail hl hr hv j.val))

#print axioms measurable_clockTail
#print axioms first_clock_tail_partition

end RegularIntervalPreparation
