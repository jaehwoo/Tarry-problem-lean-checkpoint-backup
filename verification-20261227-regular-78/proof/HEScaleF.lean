import HEScaleD

/-! II1472, II1545–1555. Each lower bound holds even after the right-hand
sides in I1936–1957 are relaxed by a common nonnegative d. For exactness
we exhibit a feasible minimizer in the unrelaxed region. -/
namespace PaperII.Finite78

theorem row10 : Tight 7 10 ∧ Tight 8 10 := by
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

theorem row11 : Tight 7 11 ∧ Tight 8 11 := by
  constructor
  · constructor
    · intro d x y z hd h
      simp only [enlarged, window] at h
      norm_num [stated_price, chi_seven, rx, ry, rz, entry, seven,
        minimumTail, samples, costs]
      linarith
    · exact ⟨2, 0, 0, by norm_num [region, enlarged, window], by
        norm_num [stated_price, chi_seven, rx, ry, rz, entry, seven,
          minimumTail, samples, costs]⟩
  · constructor
    · intro d x y z hd h
      simp only [enlarged, window] at h
      norm_num [stated_price, chi_eight, rx, ry, rz, entry, eight,
        minimumTail, samples, costs]
      linarith
    · exact ⟨2, 0, 0, by norm_num [region, enlarged, window], by
        norm_num [stated_price, chi_eight, rx, ry, rz, entry, eight,
          minimumTail, samples, costs]⟩

theorem row12 : Tight 7 12 ∧ Tight 8 12 := by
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

theorem row13 : Tight 7 13 ∧ Tight 8 13 := by
  constructor
  · constructor
    · intro d x y z hd h
      simp only [enlarged, window] at h
      norm_num [stated_price, chi_seven, rx, ry, rz, entry, seven,
        minimumTail, samples, costs]
      linarith
    · exact ⟨2, 0, 0, by norm_num [region, enlarged, window], by
        norm_num [stated_price, chi_seven, rx, ry, rz, entry, seven,
          minimumTail, samples, costs]⟩
  · constructor
    · intro d x y z hd h
      simp only [enlarged, window] at h
      norm_num [stated_price, chi_eight, rx, ry, rz, entry, eight,
        minimumTail, samples, costs]
      linarith
    · exact ⟨2, 0, 0, by norm_num [region, enlarged, window], by
        norm_num [stated_price, chi_eight, rx, ry, rz, entry, eight,
          minimumTail, samples, costs]⟩

theorem row14 : Tight 7 14 ∧ Tight 8 14 := by
  constructor
  · constructor
    · intro d x y z hd h
      simp only [enlarged, window] at h
      norm_num [stated_price, chi_seven, rx, ry, rz, entry, seven,
        minimumTail, samples, costs]
      linarith
    · exact ⟨1, 1, 0, by norm_num [region, enlarged, window], by
        norm_num [stated_price, chi_seven, rx, ry, rz, entry, seven,
          minimumTail, samples, costs]⟩
  · constructor
    · intro d x y z hd h
      simp only [enlarged, window] at h
      norm_num [stated_price, chi_eight, rx, ry, rz, entry, eight,
        minimumTail, samples, costs]
      linarith
    · exact ⟨1, 1, 0, by norm_num [region, enlarged, window], by
        norm_num [stated_price, chi_eight, rx, ry, rz, entry, eight,
          minimumTail, samples, costs]⟩

theorem row15 : Tight 7 15 ∧ Tight 8 15 := by
  constructor
  · constructor
    · intro d x y z hd h
      simp only [enlarged, window] at h
      norm_num [stated_price, chi_seven, rx, ry, rz, entry, seven,
        minimumTail, samples, costs]
      linarith
    · exact ⟨1, 0, 0, by norm_num [region, enlarged, window], by
        norm_num [stated_price, chi_seven, rx, ry, rz, entry, seven,
          minimumTail, samples, costs]⟩
  · constructor
    · intro d x y z hd h
      simp only [enlarged, window] at h
      norm_num [stated_price, chi_eight, rx, ry, rz, entry, eight,
        minimumTail, samples, costs]
      linarith
    · exact ⟨1, 0, 0, by norm_num [region, enlarged, window], by
        norm_num [stated_price, chi_eight, rx, ry, rz, entry, eight,
          minimumTail, samples, costs]⟩

theorem row16 : Tight 7 16 ∧ Tight 8 16 := by
  constructor
  · constructor
    · intro d x y z hd h
      simp only [enlarged, window] at h
      norm_num [stated_price, chi_seven, rx, ry, rz, entry, seven,
        minimumTail, samples, costs]
      linarith
    · exact ⟨0, 1, 0, by norm_num [region, enlarged, window], by
        norm_num [stated_price, chi_seven, rx, ry, rz, entry, seven,
          minimumTail, samples, costs]⟩
  · constructor
    · intro d x y z hd h
      simp only [enlarged, window] at h
      norm_num [stated_price, chi_eight, rx, ry, rz, entry, eight,
        minimumTail, samples, costs]
      linarith
    · exact ⟨0, 1, 0, by norm_num [region, enlarged, window], by
        norm_num [stated_price, chi_eight, rx, ry, rz, entry, eight,
          minimumTail, samples, costs]⟩

#print axioms row10
#print axioms row11
#print axioms row12
#print axioms row13
#print axioms row14
#print axioms row15
#print axioms row16
end PaperII.Finite78
