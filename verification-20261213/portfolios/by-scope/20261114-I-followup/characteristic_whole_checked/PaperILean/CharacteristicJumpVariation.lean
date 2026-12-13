import PaperILean.CommonMonotonePartition

/-! Bounded values at the finitely many crossing times may jump. Variation on
the open monotonicity intervals and these jumps are both included. -/

namespace PaperI.Characteristic

open Set
open scoped ENNReal

private theorem eVariationOn_add_le (f g : ℝ → ℝ) (S : Set ℝ) :
    eVariationOn (fun x => f x + g x) S ≤ eVariationOn f S + eVariationOn g S := by
  apply iSup_le
  rintro ⟨n, ⟨t, hmono, hmem⟩⟩
  calc
    _ ≤ ∑ i ∈ Finset.range n, (edist (f (t (i+1))) (f (t i)) +
        edist (g (t (i+1))) (g (t i))) := by
      apply Finset.sum_le_sum
      intro i _
      simp only [edist_dist, Real.dist_eq]
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = |(f (t (i+1)) - f (t i)) + (g (t (i+1)) - g (t i))| := by
          congr 1
          ring
        _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (eVariationOn.sum_le f n hmono hmem) (eVariationOn.sum_le g n hmono hmem)

private theorem eVariationOn_Icc_le_of_monotone_interior {f : ℝ → ℝ} {a b M : ℝ}
    (hab : a < b) (hM : ∀ x ∈ Icc a b, |f x| ≤ M) (hf : MonotoneOn f (Ioo a b)) :
    eVariationOn f (Icc a b) ≤ ENNReal.ofReal (6 * M) := by
  classical
  let g x := if x = a then -M else if x = b then M else f x
  let l x := if x = a then f a + M else 0
  let r x := if x = b then f b - M else 0
  have ha := abs_le.mp (hM a ⟨le_rfl, hab.le⟩)
  have hb := abs_le.mp (hM b ⟨hab.le, le_rfl⟩)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a ⟨le_rfl, hab.le⟩)
  have hg : MonotoneOn g (Icc a b) := by
    intro x hx y hy hxy
    by_cases hxa : x = a
    · subst x
      by_cases hya : y = a
      · simp [g, hya]
      by_cases hyb : y = b
      · simp [g, hya, hyb, hab.ne.symm]
        linarith
      · simpa [g, hya, hyb] using (abs_le.mp (hM y hy)).1
    by_cases hxb : x = b
    · have hyb : y = b := le_antisymm hy.2 (hxb ▸ hxy)
      rw [hxb, hyb]
    have hya : y ≠ a := by
      intro hya
      exact hxa (le_antisymm (hya ▸ hxy) hx.1)
    by_cases hyb : y = b
    · simpa [g, hxa, hxb, hya, hyb, hab.ne.symm] using (abs_le.mp (hM x hx)).2
    · simpa [g, hxa, hxb, hya, hyb] using hf
        ⟨lt_of_le_of_ne hx.1 (Ne.symm hxa), lt_of_le_of_ne hx.2 hxb⟩
        ⟨lt_of_le_of_ne hy.1 (Ne.symm hya), lt_of_le_of_ne hy.2 hyb⟩ hxy
  have hl : AntitoneOn l (Icc a b) := by
    intro x hx y hy hxy
    by_cases hya : y = a
    · rw [show x = a from le_antisymm (hya ▸ hxy) hx.1, hya]
    by_cases hxa : x = a
    · simp [l, hxa, hya]
      linarith [ha.1]
    · simp [l, hxa, hya]
  have hr : AntitoneOn r (Icc a b) := by
    intro x hx y hy hxy
    by_cases hxb : x = b
    · rw [hxb, show y = b from le_antisymm hy.2 (hxb ▸ hxy)]
    by_cases hyb : y = b
    · simp [r, hxb, hyb]
      linarith [hb.2]
    · simp [r, hxb, hyb]
  have hgB : eVariationOn g (Icc a b) ≤ ENNReal.ofReal (2*M) := by
    refine (eVariationOn_Icc_le_of_monotone_or_antitone g hab.le (Or.inl hg)).trans ?_
    have ht : 0 ≤ M - -M := by linarith
    apply ENNReal.ofReal_le_ofReal
    simp only [g, if_pos rfl, if_neg hab.ne.symm, if_true, abs_of_nonneg ht]
    linarith
  have hlB : eVariationOn l (Icc a b) ≤ ENNReal.ofReal (2*M) := by
    refine (eVariationOn_Icc_le_of_monotone_or_antitone l hab.le (Or.inr hl)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    simp only [l, if_pos rfl, if_neg hab.ne.symm, zero_sub, abs_neg]
    rw [abs_of_nonneg (by linarith [ha.1])]
    linarith [ha.2]
  have hrB : eVariationOn r (Icc a b) ≤ ENNReal.ofReal (2*M) := by
    refine (eVariationOn_Icc_le_of_monotone_or_antitone r hab.le (Or.inr hr)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    simp only [r, if_pos rfl, if_neg hab.ne, sub_zero]
    rw [abs_of_nonpos (sub_nonpos.mpr hb.2)]
    linarith [hb.1]
  have hEq : EqOn f (fun x => (g x + l x) + r x) (Icc a b) := by
    intro x _
    by_cases hxa : x = a
    · simp [g, l, r, hxa, hab.ne]
    by_cases hxb : x = b
    · simp [g, l, r, hxa, hxb, hab.ne.symm]
    · simp [g, l, r, hxa, hxb]
  rw [eVariationOn.eq_of_eqOn hEq]
  calc
    _ ≤ (eVariationOn g (Icc a b) + eVariationOn l (Icc a b)) + eVariationOn r (Icc a b) :=
      (eVariationOn_add_le (fun x => g x + l x) r _).trans
        (add_le_add_right (eVariationOn_add_le g l _) _)
    _ ≤ (ENNReal.ofReal (2*M) + ENNReal.ofReal (2*M)) + ENNReal.ofReal (2*M) :=
      add_le_add (add_le_add hgB hlB) hrB
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-- The variation includes values at all cut points that belong to the time
interval. Values at either excluded endpoint of the interval are irrelevant. -/
theorem characteristic_variation_on_cut_intervals {f : ℝ → ℝ} {I : Set ℝ}
    {a b M : ℝ} {C : Finset ℝ} (ha : a ∈ C) (hb : b ∈ C)
    (hC : ∀ c ∈ C, c ∈ Icc a b) (hIopen : Ioo a b ⊆ I) (hIclosed : I ⊆ Icc a b)
    (hM : 0 ≤ M) (hf : ∀ x ∈ I, |f x| ≤ M)
    (hmono : ∀ u ∈ C, ∀ v ∈ C, u < v → (∀ c ∈ C, c ∉ Ioo u v) →
      MonotoneOn f (Ioo u v) ∨ AntitoneOn f (Ioo u v)) :
    eVariationOn f I ≤ ENNReal.ofReal (6 * (C.card : ℝ) * M) := by
  classical
  let g x := if x ∈ I then f x else 0
  have hgM : ∀ x, |g x| ≤ M := by
    intro x
    by_cases hx : x ∈ I
    · simpa [g, hx] using hf x hx
    · simp [g, hx, hM]
  obtain ⟨n, t, hn, ht0, htn, ht, hadj⟩ := exists_sorted_cut_partition C ha hb hC
  have hEqual : EqOn f g I := fun x hx => by simp [g, hx]
  rw [eVariationOn.eq_of_eqOn hEqual]
  apply (eVariationOn.mono g hIclosed).trans
  rw [← ht0, ← htn, eVariationOn_Icc_eq_sum_adjacent g t n ht]
  calc
    _ ≤ ∑ _j ∈ Finset.range n, ENNReal.ofReal (6*M) := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hu, hv, hlt, hgap⟩ := hadj j (Finset.mem_range.mp hj)
      have hEq : EqOn f g (Ioo (t j) (t (j+1))) := by
        apply hEqual.mono
        exact (Ioo_subset_Ioo (hC _ hu).1 (hC _ hv).2).trans hIopen
      rcases hmono _ hu _ hv hlt hgap with hInc | hDec
      · exact eVariationOn_Icc_le_of_monotone_interior hlt (fun x _ => hgM x)
          (fun x hx y hy hxy => by simpa only [← hEq hx, ← hEq hy] using hInc hx hy hxy)
      · rw [← eVariationOn_neg_real]
        refine eVariationOn_Icc_le_of_monotone_interior hlt
          (fun x _ => by simpa only [abs_neg] using hgM x) ?_
        intro x hx y hy hxy
        simpa only [← hEq hx, ← hEq hy] using neg_le_neg (hDec hx hy hxy)
    _ = ENNReal.ofReal ((n : ℝ) * (6*M)) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      simp
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hCount : (n : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast (Nat.le.intro hn)
      nlinarith

end PaperI.Characteristic
