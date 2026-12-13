import ShellClock

open Set RegularIntervalPreparation
namespace PaperI.ShellBinary

/-- Adapted from MeasurableSampleLevels.measurable_level_time.
Only fixed-coordinate sections need to be measurable. Use distance from
the smaller ordinary coordinate, with target L-y for a reversed cut. -/
theorem inverse_sections {X : Type*} [MeasurableSpace X]
    (T : X → ℝ → ℝ) {a b y : X → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hy : Measurable y)
    (ht : ∀ c, Measurable fun x => T x c)
    (hab : ∀ x, a x ≤ b x)
    (hc : ∀ x, ContinuousOn (T x) (Icc (a x) (b x)))
    (hm : ∀ x, StrictMonoOn (T x) (Icc (a x) (b x)))
    (hr : ∀ x, y x ∈ Icc (T x (a x)) (T x (b x))) :
    ∃ p : X → ℝ, Measurable p ∧ ∀ x, p x ∈ Icc (a x) (b x) ∧ T x (p x) = y x ∧
      ∀ z ∈ Icc (a x) (b x), T x z = y x → z = p x := by
  have hex : ∀ x, ∃ z ∈ Icc (a x) (b x), T x z = y x :=
    fun x => intermediate_value_Icc (hab x) (hc x) (hr x)
  choose p hp he using hex
  refine ⟨p, ?_, fun x => ⟨hp x,he x, fun z hz h => (hm x).injOn hz (hp x) (h.trans (he x).symm)⟩⟩
  apply measurable_of_Iio
  intro c
  have eq : p ⁻¹' Iio c = {x | b x < c} ∪
      (({x | a x ≤ c} ∩ {x | c ≤ b x}) ∩ {x | y x < T x c}) := by
    ext x
    change p x < c ↔ b x < c ∨ ((a x ≤ c ∧ c ≤ b x) ∧ y x < T x c)
    rw [← he x]
    constructor
    · intro h
      rcases lt_or_ge (b x) c with h' | h'
      · exact Or.inl h'
      · have m : c ∈ Icc (a x) (b x) := ⟨(hp x).1.trans h.le,h'⟩
        exact Or.inr ⟨m,hm x (hp x) m h⟩
    · rintro (h | ⟨m,h⟩)
      · exact (hp x).2.trans_lt h
      · exact ((hm x).lt_iff_lt (hp x) m).mp h
  rw [eq]
  exact (measurableSet_lt hb measurable_const).union
    (((measurableSet_le ha measurable_const).inter (measurableSet_le measurable_const hb)).inter
      (measurableSet_lt hy (ht c)))

theorem inverse_clock {X : Type*} [MeasurableSpace X] {a b y : X → ℝ} {v : X × ℝ → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hy : Measurable y) (hv : Measurable v)
    (hab : ∀ x, a x ≤ b x) :
    let T := fun x r => clockTail (fun _ => a) (fun _ _ => r) v 0 x
    (∀ x, ContinuousOn (T x) (Icc (a x) (b x))) →
    (∀ x, StrictMonoOn (T x) (Icc (a x) (b x))) →
    (∀ x, y x ∈ Icc (T x (a x)) (T x (b x))) →
    ∃ p : X → ℝ, Measurable p ∧ ∀ x, p x ∈ Icc (a x) (b x) ∧ T x (p x) = y x ∧
      ∀ z ∈ Icc (a x) (b x), T x z = y x → z = p x := by
  intro T hc hm hr
  exact inverse_sections T ha hb hy
    (fun c => measurable_clockTail (fun _ => ha) (fun _ => measurable_const) hv 0) hab hc hm hr

#print axioms inverse_sections
#print axioms inverse_clock
end PaperI.ShellBinary
