import HEScaleD

/-! II1472, II1545–1555. Each lower bound holds even after the right-hand
sides in I1936–1957 are relaxed by a common nonnegative d. For exactness
we exhibit a feasible minimizer in the unrelaxed region. -/
namespace PaperII.Finite78

theorem row17 : Tight 7 17 ∧ Tight 8 17 := by
  constructor
  · constructor
    · intro d x y z hd h
      simp only [enlarged, window] at h
      norm_num [stated_price, chi_seven, rx, ry, rz, entry, seven,
        minimumTail, samples, costs]
      linarith
    · exact ⟨1, 0, 1, by norm_num [region, enlarged, window], by
        norm_num [stated_price, chi_seven, rx, ry, rz, entry, seven,
          minimumTail, samples, costs]⟩
  · constructor
    · intro d x y z hd h
      simp only [enlarged, window] at h
      norm_num [stated_price, chi_eight, rx, ry, rz, entry, eight,
        minimumTail, samples, costs]
      linarith
    · exact ⟨1, 0, 1, by norm_num [region, enlarged, window], by
        norm_num [stated_price, chi_eight, rx, ry, rz, entry, eight,
          minimumTail, samples, costs]⟩

theorem row18 : Tight 7 18 ∧ Tight 8 18 := by
  constructor
  · constructor
    · intro d x y z hd h
      simp only [enlarged, window] at h
      norm_num [stated_price, chi_seven, rx, ry, rz, entry, seven,
        minimumTail, samples, costs]
      linarith
    · exact ⟨1, 0, 1, by norm_num [region, enlarged, window], by
        norm_num [stated_price, chi_seven, rx, ry, rz, entry, seven,
          minimumTail, samples, costs]⟩
  · constructor
    · intro d x y z hd h
      simp only [enlarged, window] at h
      norm_num [stated_price, chi_eight, rx, ry, rz, entry, eight,
        minimumTail, samples, costs]
      linarith
    · exact ⟨1, 0, 1, by norm_num [region, enlarged, window], by
        norm_num [stated_price, chi_eight, rx, ry, rz, entry, eight,
          minimumTail, samples, costs]⟩

theorem row19 : Tight 7 19 ∧ Tight 8 19 := by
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

theorem row20 : Tight 7 20 ∧ Tight 8 20 := by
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

theorem row21 : Tight 7 21 ∧ Tight 8 21 := by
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

theorem row22 : Tight 7 22 ∧ Tight 8 22 := by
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

#print axioms row17
#print axioms row18
#print axioms row19
#print axioms row20
#print axioms row21
#print axioms row22
end PaperII.Finite78
