import RegularHalfArcStop

open Set MeasureTheory
noncomputable section
namespace RegularIntervalPreparation

/-- Distance from the endpoint toward which the shells accumulate. Defined without abs so
that its order is the ordinary left-to-right order on the left half and the reverse on the right. -/
def endpointDistance (side : HalfArcEnd) (a b s : ℝ) : ℝ :=
  match side with
  | .left => s-a
  | .right => b-s

theorem halfArcWidth_antitone {a b : ℝ} (hab : a ≤ b) : Antitone (halfArcWidth a b) := by
  apply antitone_nat_of_succ_le
  intro n
  have hnn : 0 ≤ halfArcWidth a b n := by
    unfold halfArcWidth
    exact div_nonneg (div_nonneg (sub_nonneg.mpr hab) (by norm_num)) (by positivity)
  have he : halfArcWidth a b (n+1) = halfArcWidth a b n / 2 := by
    simp only [halfArcWidth,pow_succ,div_div]
    ring
  rw [he]; linarith

/-- With the inner endpoint of a shell assigned to the next remainder, every point on a
closed half has exactly one owner: the terminal remainder, or the stated peeled shell. -/
theorem terminal_or_unique_shell {a b r : ℝ} (hab : a ≤ b) (N : ℕ)
    (hr : r ≤ halfArcWidth a b 0) :
    (r ≤ halfArcWidth a b N ∧ ¬ ∃ j < N, halfArcWidth a b (j+1) < r ∧ r ≤ halfArcWidth a b j) ∨
    (halfArcWidth a b N < r ∧ ∃! j : ℕ,
      j < N ∧ halfArcWidth a b (j+1) < r ∧ r ≤ halfArcWidth a b j) := by
  have hmono := halfArcWidth_antitone hab
  by_cases ht : r ≤ halfArcWidth a b N
  · refine Or.inl ⟨ht, ?_⟩
    rintro ⟨j,hj,hinner,_⟩
    exact (not_lt_of_ge (ht.trans (hmono (show j+1 ≤ N from hj)))) hinner
  · have hex : ∃ n : ℕ, halfArcWidth a b n < r := ⟨N, lt_of_not_ge ht⟩
    let n := Nat.find hex
    have hh : halfArcWidth a b n < r := Nat.find_spec hex
    have hp : ∀ m < n, r ≤ halfArcWidth a b m := fun m hm => not_lt.mp (Nat.find_min hex hm)
    have hn : n ≤ N := Nat.find_min' hex (lt_of_not_ge ht)
    have hnpos : n ≠ 0 := fun hz => (not_lt_of_ge hr) (hz ▸ hh)
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hnpos
    have hjlt : j < N := by omega
    have hin : halfArcWidth a b (j+1) < r := by simpa only [hj] using hh
    have hout : r ≤ halfArcWidth a b j := hp j (by omega)
    refine Or.inr ⟨lt_of_not_ge ht,j,⟨hjlt,hin,hout⟩,?_⟩
    rintro l ⟨_,hl,hu⟩
    rcases lt_trichotomy l j with h | h | h
    · exact False.elim ((not_le_of_gt hl) (hout.trans (hmono (show l+1 ≤ j from h))))
    · exact h
    · exact False.elim ((not_le_of_gt hin) (hu.trans (hmono (show j+1 ≤ l from h))))

/-- Borel membership of a supplied ordinary group-coordinate readout in the final closed
remainder and each half-open shell. The measurable index can depend on the same parameter. -/
theorem measurable_terminal_and_shells {X : Type*} [MeasurableSpace X] (side : HalfArcEnd)
    {a b s : X → ℝ} {N : X → ℕ} (ha : Measurable a) (hb : Measurable b)
    (hs : Measurable s) (hN : Measurable N) :
    let r := fun x => endpointDistance side (a x) (b x) (s x)
    MeasurableSet {x | 0 ≤ r x ∧ r x ≤ halfArcWidth (a x) (b x) (N x)} ∧
    ∀ j, MeasurableSet {x | j < N x ∧ halfArcWidth (a x) (b x) (j+1) < r x ∧
      r x ≤ halfArcWidth (a x) (b x) j} := by
  let r := fun x => endpointDistance side (a x) (b x) (s x)
  have hm : Measurable r := by cases side <;> first | exact hs.sub ha | exact hb.sub hs
  have hw (j : ℕ) : Measurable (fun x => halfArcWidth (a x) (b x) j) :=
    ((hb.sub ha).div_const 2).div_const _
  have hvar : Measurable (fun x => halfArcWidth (a x) (b x) (N x)) := by
    unfold halfArcWidth
    exact ((hb.sub ha).div_const 2).div ((measurable_of_countable (fun n : ℕ => (2:ℝ)^n)).comp hN)
  exact ⟨(measurableSet_le measurable_const hm).inter (measurableSet_le hm hvar), fun j =>
    (measurableSet_lt measurable_const hN).inter ((measurableSet_lt (hw _) hm).inter
        (measurableSet_le hm (hw _)))⟩

#print axioms terminal_or_unique_shell
#print axioms measurable_terminal_and_shells
end RegularIntervalPreparation
