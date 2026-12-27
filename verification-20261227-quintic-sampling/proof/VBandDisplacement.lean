import DBandDisplacement

/-! II1152. In the last row count powers of two down from the largest
admissible w band. This does not charge an extra logarithm at H⁻⁸⁹. -/
noncomputable section
open Finset
namespace PaperII.VChart

abbrev index := DChart.index
abbrev geo := DChart.geo
export DChart (index_bounds geo_sum geo_power geo_nonneg)

def tail (k j : ℕ) := geo j + if j ≤ k then 2 * geo (k-j) else 0

theorem down (k j : ℕ) : geo j ≤ tail k j := by
  apply le_add_of_nonneg_right
  split
  · exact mul_nonneg (by norm_num) (geo_nonneg _)
  · exact le_rfl

theorem tail_nonneg (k j : ℕ) : 0 ≤ tail k j := (geo_nonneg _).trans (down _ _)

theorem tail_sum (I : Finset ℕ) (k : ℕ) : ∑ j ∈ I, tail k j ≤ 6 := by
  simp only [tail,sum_add_distrib]
  rw [← sum_filter,← mul_sum]
  let J := I.filter (fun j => j ≤ k)
  have hi : Set.InjOn (fun j => k-j) (↑J) := by
    intro i hi j hj h
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    change k-i = k-j at h
    omega
  have ht := geo_sum (J.image (fun j => k-j))
  rw [sum_image hi] at ht
  exact (add_le_add (geo_sum I) (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2))).trans_eq
    (by norm_num)

theorem reverse_seventh {W B : ℝ} (hw : 1 ≤ W) (hc : W ≤ B) :
    W^7 ≤ B^7 * tail (index B) (index W) := by
  have hw' : 0 < W := zero_lt_one.trans_le hw
  have hb : 0 < B := hw'.trans_le hc
  have h : index W ≤ index B := Nat.log_mono_right (Nat.floor_mono hc)
  have ht : 2 * geo (index B-index W) ≤ tail (index B) (index W) := by
    rw [tail,if_pos h]
    exact le_add_of_nonneg_left (geo_nonneg _)
  have h₀ : W ≤ B * (2 * geo (index B-index W)) := by
    rw [show geo (index B-index W) = ((2:ℝ)^(index B-index W))⁻¹ from rfl,← mul_assoc,
      ← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    calc
      _ ≤ (2:ℝ)^(index W+1) * 2^(index B-index W) := by gcongr; exact (index_bounds hw).2.le
      _ = (2:ℝ)^index B * 2 := by rw [← pow_add,show index W+1+(index B-index W) =
        index B+1 by omega,pow_succ]
      _ ≤ _ := by gcongr; exact (index_bounds (hw.trans hc)).1
  calc
    W^7 = W^6 * W := by ring
    _ ≤ B^6 * (B * tail (index B) (index W)) := by
      exact mul_le_mul (pow_le_pow_left₀ hw'.le hc 6)
        (h₀.trans (mul_le_mul_of_nonneg_left ht hb.le)) hw'.le (by positivity)
    _ = _ := by ring

#print axioms down
#print axioms tail_nonneg
#print axioms tail_sum
#print axioms reverse_seventh
end PaperII.VChart
