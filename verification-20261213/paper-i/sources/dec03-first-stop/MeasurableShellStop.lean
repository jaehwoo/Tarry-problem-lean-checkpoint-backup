import ClockTail
import RegularShell

open Set MeasureTheory

namespace RegularIntervalPreparation

/-- The fibre formula depends only on the first-hit property. -/
theorem first_unit_tail_fiber {X : Type*} (t : ℕ → X → ℝ) (stop : X → ℕ)
    (hit : ∀ x, t (stop x) x ≤ 1)
    (earlier : ∀ x j, j < stop x → 1 < t j x) (n : ℕ) :
    {x | stop x = n} = {x | t n x ≤ 1} ∩ ⋂ j : Fin n, {x | 1 < t j.val x} := by
  ext x
  simp only [mem_setOf_eq, mem_inter_iff, mem_iInter]
  constructor
  · rintro rfl
    exact ⟨hit x, fun j => earlier x j.val j.isLt⟩
  · rintro ⟨hn, hj⟩
    rcases lt_trichotomy (stop x) n with h | h | h
    · exact False.elim ((not_lt_of_ge (hit x)) (hj ⟨stop x, h⟩))
    · exact h
    · exact False.elim ((not_lt_of_ge hn) (earlier x n h))

/-- A uniform geometric upper bound and measurable coordinate lengths suffice.
The cutoff is independent of the parameter. -/
theorem measurable_first_unit_tail {X : Type*} [MeasurableSpace X]
    (T : ℝ) (t : ℕ → X → ℝ) (hm : ∀ n, Measurable (t n))
    (hbound : ∀ n x, t n x ≤ T / (2 : ℝ) ^ n) :
    ∃ stop : X → ℕ, Measurable stop ∧
      (∀ n, {x | stop x = n} = {x | t n x ≤ 1} ∩ ⋂ j : Fin n, {x | 1 < t j.val x}) ∧
      ∀ x, stop x ≤ (⌈T⌉₊).log2 + 1 ∧ t (stop x) x ≤ 1 ∧
        ∀ j < stop x, 1 < t j x := by
  classical
  choose stop hN hit earlier using
    fun x => first_unit_tail T (fun n => t n x) (fun n => hbound n x)
  have hf := first_unit_tail_fiber t stop hit earlier
  refine ⟨stop, ?_, hf, fun x => ⟨hN x, hit x, earlier x⟩⟩
  apply measurable_to_countable'
  intro n
  change MeasurableSet {x | stop x = n}
  rw [hf n]
  exact (measurableSet_le (hm n) measurable_const).inter
    (MeasurableSet.iInter fun j => measurableSet_lt measurable_const (hm j.val))

/-- Measurable stopping for absolute clock lengths on moving remainder intervals. -/
theorem first_clock_tail_partition {X : Type*} [MeasurableSpace X]
    (C L : ℝ) (hC : 0 ≤ C) (lo hi : ℕ → X → ℝ) (speed : X × ℝ → ℝ)
    (hl : ∀ n, Measurable (lo n)) (hr : ∀ n, Measurable (hi n))
    (hv : Measurable speed) (hord : ∀ n x, lo n x ≤ hi n x)
    (hw : ∀ n x, hi n x - lo n x ≤ L / (2 : ℝ) ^ n)
    (hint : ∀ n x, IntegrableOn (fun s => |speed (x,s)|) (Ioo (lo n x) (hi n x)))
    (hb : ∀ n x s, s ∈ Ioo (lo n x) (hi n x) → |speed (x,s)| ≤ C) :
    ∃ stop : X → ℕ,
      (∀ n, MeasurableSet {x | stop x = n}) ∧
      ∀ x, stop x ≤ (⌈C * L⌉₊).log2 + 1 ∧ clockTail lo hi speed (stop x) x ≤ 1 ∧
        ∀ j < stop x, 1 < clockTail lo hi speed j x := by
  obtain ⟨stop, hm, _, hs⟩ := measurable_first_unit_tail (C * L) (clockTail lo hi speed)
    (measurable_clockTail hl hr hv) (clockTail_le C L hC lo hi speed hord hw hint hb)
  exact ⟨stop, fun n => hm (measurableSet_singleton n), hs⟩

#print axioms first_unit_tail_fiber
#print axioms measurable_first_unit_tail
#print axioms first_clock_tail_partition

end RegularIntervalPreparation
