import HEScaleDomains

/-! II1472, II1545–1555. Each lower bound holds even after the right-hand
sides in I1936–1957 are relaxed by a common nonnegative d. For exactness
we exhibit a feasible minimizer in the unrelaxed region. -/
namespace PaperII.Finite78

theorem stated_price (k i : ℕ) (x y z : ℝ) :
    price k i x y z =
      ((PaperI.chi k : ℝ) - rx k i) * (costs i x y z).ax +
      ((PaperI.chi k : ℝ) - ry k i) * (costs i x y z).ay +
      ((PaperI.chi k : ℝ) - rz k i) * (costs i x y z).az -
      ((samples i : ℝ) - 1) * (costs i x y z).n := rfl

#print axioms stated_price

theorem row01 : Tight 7 1 ∧ Tight 8 1 := by
  constructor
  · constructor
    · intro d x y z hd h
      simp only [enlarged, window] at h
      norm_num [stated_price, chi_seven, rx, ry, rz, entry, seven,
        minimumTail, samples, costs]
      linarith
    · exact ⟨0, 0, 0, by norm_num [region, enlarged, window], by
        norm_num [stated_price, chi_seven, rx, ry, rz, entry, seven,
          minimumTail, samples, costs]⟩
  · constructor
    · intro d x y z hd h
      simp only [enlarged, window] at h
      norm_num [stated_price, chi_eight, rx, ry, rz, entry, eight,
        minimumTail, samples, costs]
      linarith
    · exact ⟨0, 0, 0, by norm_num [region, enlarged, window], by
        norm_num [stated_price, chi_eight, rx, ry, rz, entry, eight,
          minimumTail, samples, costs]⟩

theorem row02 : Tight 7 2 ∧ Tight 8 2 := by
  constructor
  · constructor
    · intro d x y z hd h
      simp only [enlarged, window] at h
      norm_num [stated_price, chi_seven, rx, ry, rz, entry, seven,
        minimumTail, samples, costs]
      linarith
    · exact ⟨0, 0, 0, by norm_num [region, enlarged, window], by
        norm_num [stated_price, chi_seven, rx, ry, rz, entry, seven,
          minimumTail, samples, costs]⟩
  · constructor
    · intro d x y z hd h
      simp only [enlarged, window] at h
      norm_num [stated_price, chi_eight, rx, ry, rz, entry, eight,
        minimumTail, samples, costs]
      linarith
    · exact ⟨0, 0, 0, by norm_num [region, enlarged, window], by
        norm_num [stated_price, chi_eight, rx, ry, rz, entry, eight,
          minimumTail, samples, costs]⟩

theorem row03 : Tight 7 3 ∧ Tight 8 3 := by
  constructor
  · constructor
    · intro d x y z hd h
      simp only [enlarged, window] at h
      norm_num [stated_price, chi_seven, rx, ry, rz, entry, seven,
        minimumTail, samples, costs]
      linarith
    · exact ⟨0, 0, 0, by norm_num [region, enlarged, window], by
        norm_num [stated_price, chi_seven, rx, ry, rz, entry, seven,
          minimumTail, samples, costs]⟩
  · constructor
    · intro d x y z hd h
      simp only [enlarged, window] at h
      norm_num [stated_price, chi_eight, rx, ry, rz, entry, eight,
        minimumTail, samples, costs]
      linarith
    · exact ⟨0, 0, 0, by norm_num [region, enlarged, window], by
        norm_num [stated_price, chi_eight, rx, ry, rz, entry, eight,
          minimumTail, samples, costs]⟩

theorem row04 : Tight 7 4 ∧ Tight 8 4 := by
  constructor
  · constructor
    · intro d x y z hd h
      simp only [enlarged, window] at h
      norm_num [stated_price, chi_seven, rx, ry, rz, entry, seven,
        minimumTail, samples, costs]
      linarith
    · exact ⟨0, 0, 0, by norm_num [region, enlarged, window], by
        norm_num [stated_price, chi_seven, rx, ry, rz, entry, seven,
          minimumTail, samples, costs]⟩
  · constructor
    · intro d x y z hd h
      simp only [enlarged, window] at h
      norm_num [stated_price, chi_eight, rx, ry, rz, entry, eight,
        minimumTail, samples, costs]
      linarith
    · exact ⟨0, 0, 0, by norm_num [region, enlarged, window], by
        norm_num [stated_price, chi_eight, rx, ry, rz, entry, eight,
          minimumTail, samples, costs]⟩

theorem row05 : Tight 7 5 ∧ Tight 8 5 := by
  constructor
  · constructor
    · intro d x y z hd h
      simp only [enlarged, window] at h
      norm_num [stated_price, chi_seven, rx, ry, rz, entry, seven,
        minimumTail, samples, costs]
      linarith
    · exact ⟨0, 0, 0, by norm_num [region, enlarged, window], by
        norm_num [stated_price, chi_seven, rx, ry, rz, entry, seven,
          minimumTail, samples, costs]⟩
  · constructor
    · intro d x y z hd h
      simp only [enlarged, window] at h
      norm_num [stated_price, chi_eight, rx, ry, rz, entry, eight,
        minimumTail, samples, costs]
      linarith
    · exact ⟨0, 0, 0, by norm_num [region, enlarged, window], by
        norm_num [stated_price, chi_eight, rx, ry, rz, entry, eight,
          minimumTail, samples, costs]⟩

theorem row06 : Tight 7 6 ∧ Tight 8 6 := by
  constructor
  · constructor
    · intro d x y z hd h
      simp only [enlarged, window] at h
      norm_num [stated_price, chi_seven, rx, ry, rz, entry, seven,
        minimumTail, samples, costs]
      linarith
    · exact ⟨0, 0, 0, by norm_num [region, enlarged, window], by
        norm_num [stated_price, chi_seven, rx, ry, rz, entry, seven,
          minimumTail, samples, costs]⟩
  · constructor
    · intro d x y z hd h
      simp only [enlarged, window] at h
      norm_num [stated_price, chi_eight, rx, ry, rz, entry, eight,
        minimumTail, samples, costs]
      linarith
    · exact ⟨0, 0, 0, by norm_num [region, enlarged, window], by
        norm_num [stated_price, chi_eight, rx, ry, rz, entry, eight,
          minimumTail, samples, costs]⟩

theorem row07 : Tight 7 7 ∧ Tight 8 7 := by
  constructor
  · constructor
    · intro d x y z hd h
      simp only [enlarged, window] at h
      norm_num [stated_price, chi_seven, rx, ry, rz, entry, seven,
        minimumTail, samples, costs]
      linarith
    · exact ⟨0, 0, 0, by norm_num [region, enlarged, window], by
        norm_num [stated_price, chi_seven, rx, ry, rz, entry, seven,
          minimumTail, samples, costs]⟩
  · constructor
    · intro d x y z hd h
      simp only [enlarged, window] at h
      norm_num [stated_price, chi_eight, rx, ry, rz, entry, eight,
        minimumTail, samples, costs]
      linarith
    · exact ⟨0, 0, 0, by norm_num [region, enlarged, window], by
        norm_num [stated_price, chi_eight, rx, ry, rz, entry, eight,
          minimumTail, samples, costs]⟩

theorem row08 : Tight 7 8 ∧ Tight 8 8 := by
  constructor
  · constructor
    · intro d x y z hd h
      simp only [enlarged, window] at h
      norm_num [stated_price, chi_seven, rx, ry, rz, entry, seven,
        minimumTail, samples, costs]
      linarith
    · exact ⟨0, 0, 0, by norm_num [region, enlarged, window], by
        norm_num [stated_price, chi_seven, rx, ry, rz, entry, seven,
          minimumTail, samples, costs]⟩
  · constructor
    · intro d x y z hd h
      simp only [enlarged, window] at h
      norm_num [stated_price, chi_eight, rx, ry, rz, entry, eight,
        minimumTail, samples, costs]
      linarith
    · exact ⟨0, 0, 0, by norm_num [region, enlarged, window], by
        norm_num [stated_price, chi_eight, rx, ry, rz, entry, eight,
          minimumTail, samples, costs]⟩

theorem row09 : Tight 7 9 ∧ Tight 8 9 := by
  constructor
  · constructor
    · intro d x y z hd h
      simp only [enlarged, window] at h
      norm_num [stated_price, chi_seven, rx, ry, rz, entry, seven,
        minimumTail, samples, costs]
      linarith
    · exact ⟨0, 0, 0, by norm_num [region, enlarged, window], by
        norm_num [stated_price, chi_seven, rx, ry, rz, entry, seven,
          minimumTail, samples, costs]⟩
  · constructor
    · intro d x y z hd h
      simp only [enlarged, window] at h
      norm_num [stated_price, chi_eight, rx, ry, rz, entry, eight,
        minimumTail, samples, costs]
      linarith
    · exact ⟨0, 0, 0, by norm_num [region, enlarged, window], by
        norm_num [stated_price, chi_eight, rx, ry, rz, entry, eight,
          minimumTail, samples, costs]⟩

#print axioms row01
#print axioms row02
#print axioms row03
#print axioms row04
#print axioms row05
#print axioms row06
#print axioms row07
#print axioms row08
#print axioms row09
end PaperII.Finite78
