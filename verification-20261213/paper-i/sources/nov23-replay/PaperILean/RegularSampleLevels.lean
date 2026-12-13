import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! One-sided ordered levels on a compact interpolation interval.
The coordinate is an original group coordinate relative to the fixed label.
Its shift at the corrected anchor is allowed explicitly. -/

namespace PaperI.RegularSampleLevels

open Set

theorem exists_one_sided_room {u v x : ℝ} (hx : x ∈ Icc u v) :
    (Icc x (x + (v - u) / 2) ⊆ Icc u v) ∨
    (Icc (x - (v - u) / 2) x ⊆ Icc u v) := by
  by_cases h : x + (v - u) / 2 ≤ v
  · left
    exact Icc_subset_Icc hx.1 h
  · right
    exact Icc_subset_Icc (by linarith) hx.2

theorem fixed_levels_of_positive_derivative
    {q : ℝ → ℝ} {H speed err spacing : ℝ} (m : ℕ)
    (hH : 0 < H) (hspeed : 0 < speed) (herr : 0 ≤ err)
    (hspacing : err < spacing) (hroom : (m : ℝ) * spacing + err ≤ speed * H)
    (hq : ContinuousOn q (Icc 0 H)) (hstart : |q 0| ≤ err)
    (hslope : ∀ ⦃x y : ℝ⦄, x ∈ Icc 0 H → y ∈ Icc 0 H → x ≤ y →
      speed * (y - x) ≤ q y - q x) :
    ∃ t : Fin m → ℝ,
      (∀ i, 0 < t i ∧ t i ≤ H ∧ q (t i) = (↑i.val + 1) * spacing) ∧
      StrictMono t := by
  have hsp : 0 < spacing := herr.trans_lt hspacing
  have hstart' : -err ≤ q 0 ∧ q 0 ≤ err := abs_le.mp hstart
  have hend : speed * H ≤ q H - q 0 := by
    simpa using hslope (show (0 : ℝ) ∈ Icc 0 H from ⟨le_rfl, hH.le⟩)
      (show H ∈ Icc 0 H from ⟨hH.le, le_rfl⟩) hH.le
  have wit (i : Fin m) : ∃ t ∈ Icc (0 : ℝ) H, q t = (↑i.val + 1) * spacing := by
    have hi : ((i.val : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast i.isLt
    have hi0 : (1 : ℝ) ≤ (i.val : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) i.val]
    have ht : (↑i.val + 1) * spacing ∈ Icc (q 0) (q H) := by
      constructor
      · calc
          q 0 ≤ err := hstart'.2
          _ ≤ spacing := hspacing.le
          _ ≤ ((i.val : ℝ) + 1) * spacing := by simpa using mul_le_mul_of_nonneg_right hi0 hsp.le
      · have hi' := mul_le_mul_of_nonneg_right hi hsp.le
        linarith [hstart'.1]
    exact intermediate_value_Icc hH.le hq ht
  choose t ht hqt using wit
  have hzero (i : Fin m) : t i ≠ 0 := by
    intro heq
    have hi0 : (1 : ℝ) ≤ (i.val : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) i.val]
    have hle := mul_le_mul_of_nonneg_right hi0 hsp.le
    have he := hqt i
    rw [heq] at he
    linarith [hstart'.2]
  refine ⟨t, fun i => ⟨lt_of_le_of_ne (ht i).1 (hzero i).symm, (ht i).2, hqt i⟩, ?_⟩
  intro i j hij
  apply lt_of_not_ge
  intro hti
  have hi : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
  have hless := mul_lt_mul_of_pos_right (by linarith : (i.val : ℝ) + 1 < (j.val : ℝ) + 1) hsp
  have hnonneg : 0 ≤ speed * (t i - t j) := mul_nonneg hspeed.le (sub_nonneg.mpr hti)
  have hineq := hnonneg.trans (hslope (ht j) (ht i) hti)
  rw [hqt i, hqt j] at hineq
  linarith

/-- Normalized location error after freezing the actual coordinate speed. -/
theorem frozen_location_error {q : ℝ → ℝ} {u speed t err : ℝ}
    (hspeed : 0 < speed) (ht : q t = u) (he : |q t - speed * t| ≤ err) :
    |t - u / speed| ≤ err / speed := by
  rw [ht] at he
  rw [le_div_iff₀ hspeed]
  calc
    |t - u / speed| * speed = |(t - u / speed) * speed| := by rw [abs_mul, abs_of_pos hspeed]
    _ = |u - speed * t| := by rw [abs_sub_comm u]; congr 1; field_simp; ring
    _ ≤ err := he

end PaperI.RegularSampleLevels
