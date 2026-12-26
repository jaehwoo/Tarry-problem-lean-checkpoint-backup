import CurveNet

/-! II866. Unused displacements have one label, including zero.
The logarithmic factor is paid only for the unweighted w bands. -/
noncomputable section
open Finset
namespace PaperII.DChart

def index (x : ℝ) := Nat.log 2 ⌊x⌋₊
def geo (n : ℕ) := ((2:ℝ)^n)⁻¹
def tail (k j : ℕ) := geo j + if j ≤ k then 1 else 0

theorem index_bounds {x : ℝ} (hx : 1 ≤ x) :
    (2:ℝ)^index x ≤ x ∧ x < (2:ℝ)^(index x + 1) := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hf : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr hx
  unfold index
  constructor
  · have h := Nat.pow_log_le_self 2 hf.ne'
    exact (show (2:ℝ)^Nat.log 2 ⌊x⌋₊ ≤ (⌊x⌋₊:ℝ) by exact_mod_cast h).trans
      (Nat.floor_le hx0)
  · have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊x⌋₊
    exact (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast Nat.succ_le_of_lt h)

theorem log_count {x : ℝ} (hx : 1 ≤ x) : (index x : ℝ) + 1 ≤ x := by
  have h := (index x).lt_two_pow_self
  exact le_trans (by exact_mod_cast Nat.succ_le_of_lt h) (index_bounds hx).1

theorem geo_sum (I : Finset ℕ) : ∑ i ∈ I, geo i ≤ 2 := by
  have h0 : 0 ≤ (1/2:ℝ) := by norm_num
  have h1 : (1/2:ℝ) < 1 := by norm_num
  have h := ((summable_geometric_of_lt_one h0 h1).sum_le_tsum I
    (fun i _ => pow_nonneg h0 i)).trans_eq (tsum_geometric_of_lt_one h0 h1)
  norm_num [one_div,inv_pow,geo] at h ⊢
  simpa only [one_div, inv_pow] using h

theorem tail_sum (I : Finset ℕ) (k : ℕ) :
    ∑ j ∈ I, tail k j ≤ 2 + ((k:ℝ)+1) := by
  simp only [tail,sum_add_distrib]
  refine add_le_add (geo_sum I) ?_
  have h : I.filter (fun j => j ≤ k) ⊆ range (k+1) :=
    fun _ hj => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hj).2)
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  simpa only [card_range,Nat.cast_add,Nat.cast_one] using
    (Nat.cast_le.mpr (card_le_card h) : ((I.filter (fun j => j ≤ k)).card:ℝ) ≤
      ((range (k+1)).card:ℝ))

theorem geo_nonneg (n : ℕ) : 0 ≤ geo n := by unfold geo; positivity

theorem tail_nonneg (k j : ℕ) : 0 ≤ tail k j :=
  add_nonneg (geo_nonneg _) (by split <;> norm_num)

theorem geo_power {x : ℝ} {a : ℕ} (ha : 0 < a) (hx : 1 ≤ x) :
    (x^a)⁻¹ ≤ geo (index x) := by
  simpa only [one_div, geo] using one_div_le_one_div_of_le (by positivity : 0 < (2:ℝ)^index x)
    ((index_bounds hx).1.trans (le_self_pow₀ hx ha.ne'))

#print axioms index_bounds
#print axioms log_count
#print axioms geo_sum
#print axioms tail_sum
#print axioms geo_power
end PaperII.DChart
