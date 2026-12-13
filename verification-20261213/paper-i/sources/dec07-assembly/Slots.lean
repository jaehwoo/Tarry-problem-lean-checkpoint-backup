import ShellClock

open Set
noncomputable section
namespace PaperI.ShellAssembly
open ShellBinary

/-- The extra slot is the strictly positive final fraction, including a short shell. -/
def slot (L : ℝ) (s : ℕ) : Option ℕ → Prop
  | none => s = ⌊L⌋₊ ∧ (s : ℝ) < L
  | some e => block (plan ⌊L⌋₊) 0 s e

def finish (L : ℝ) (s : ℕ) : Option ℕ → ℝ
  | none => L
  | some e => s + (2 : ℝ)^e

def inside (L t : ℝ) (k : Option ℕ) :=
  ∃ s : ℕ, slot L s k ∧ (s : ℝ) < t ∧ t ≤ finish L s k

theorem slot_once {L : ℝ} {s r : ℕ} {k : Option ℕ} (h : slot L s k) (h' : slot L r k) :
    s = r := by
  cases k with
  | none => exact h.1.trans h'.1.symm
  | some e => exact once (spec _).2.1 h h'

theorem slot_bounds {L : ℝ} (hL : 0 ≤ L) {s : ℕ} {k : Option ℕ} (h : slot L s k) :
    (s : ℝ) < finish L s k ∧ finish L s k ≤ L ∧
      (match k with
      | none => finish L s k - s < 1
      | some e => finish L s k - s = (2:ℝ)^e) := by
  cases k with
  | none =>
    have hh : s = ⌊L⌋₊ ∧ (s : ℝ) < L := h
    exact ⟨hh.2,le_rfl,by simp only [finish,hh.1]; linarith [Nat.lt_floor_add_one L]⟩
  | some e =>
    exact ⟨lt_add_of_pos_right _ (by positivity : 0 < (2:ℝ)^e),
      (clock_partition hL).2.2.2.1 s e h, by simp [finish]⟩

theorem inside_unique {L t : ℝ} (hL : 0 ≤ L) (ht : t ∈ Ioc 0 L) :
    ∃! k, inside L t k := by
  rcases (clock_partition hL).2.2.2.2 t ht with ⟨h,s,e,hp,hu⟩ | ⟨h,hn⟩
  · refine ⟨some e,⟨s,hp⟩,?_⟩
    rintro (_ | f) ⟨r,hr,ht',hr'⟩
    · have he : r = ⌊L⌋₊ := hr.1
      exact False.elim ((not_lt_of_ge h) (he ▸ ht'))
    · exact congrArg some (hu r f ⟨hr,ht',hr'⟩).2
  · refine ⟨none,⟨⌊L⌋₊,⟨rfl,h.trans_le ht.2⟩,h,ht.2⟩,?_⟩
    rintro (_ | f) ⟨r,hr,ht',hr'⟩
    · rfl
    · exact False.elim (hn r f ⟨hr,ht',hr'⟩)

variable {X : Type*} [MeasurableSpace X] {L t : X → ℝ}

theorem measurable_slot (h : Measurable L) (s : ℕ) (k : Option ℕ) :
    MeasurableSet {x | slot (L x) s k} := by
  cases k with
  | none =>
    have hs : MeasurableSet {x | s = ⌊L x⌋₊} := h.nat_floor (show MeasurableSet {n : ℕ | s = n} from (Set.to_countable _).measurableSet)
    exact hs.inter (measurableSet_lt measurable_const h)
  | some e =>
    exact h.nat_floor (show MeasurableSet {n : ℕ | block (plan n) 0 s e} from
      (Set.to_countable _).measurableSet)

theorem measurable_finish (h : Measurable L) (s : ℕ) (k : Option ℕ) :
    Measurable fun x => finish (L x) s k := by
  cases k
  · exact h
  · exact measurable_const

theorem measurable_inside (h : Measurable L) (ht : Measurable t) (k : Option ℕ) :
    MeasurableSet {x | inside (L x) (t x) k} := by
  unfold inside
  rw [Set.setOf_exists]
  exact MeasurableSet.iUnion (fun s => (measurable_slot h s k).inter
    ((measurableSet_lt measurable_const ht).inter (measurableSet_le ht (measurable_finish h s k))))

#print axioms slot_bounds
#print axioms inside_unique
#print axioms measurable_inside
end PaperI.ShellAssembly
