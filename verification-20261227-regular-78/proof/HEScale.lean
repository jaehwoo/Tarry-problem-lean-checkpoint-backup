import HEScaleF
import HEScaleCentral

/-! II1468–1473(ii), II1539–1560. Each lower bound applies on the full
real polytope. The minimizers and the unique minimizing case number
show that the two recorded floors are sharp for this finite ledger. -/
noncomputable section
namespace PaperII.Finite78

theorem ledger (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 22) : Tight 7 i ∧ Tight 8 i := by
  interval_cases i
  · exact row01
  · exact row02
  · exact row03
  · exact row04
  · exact row05
  · exact row06
  · exact row07
  · exact row08
  · exact row09
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22

variable {k i : ℕ}

theorem tight (hk : k = 7 ∨ k = 8) (hi : 1 ≤ i) (hi' : i ≤ 22) : Tight k i := by
  rcases hk with rfl | rfl
  · exact (ledger i hi hi').1
  · exact (ledger i hi hi').2

theorem exact_minima (hk : k = 7 ∨ k = 8) (hi : 1 ≤ i) (hi' : i ≤ 22) :
    IsLeast {p : ℝ | ∃ x y z, region i x y z ∧ price k i x y z = p} (minimumTail k i : ℝ) := by
  obtain ⟨h,ha⟩ := tight hk hi hi'
  refine ⟨ha,?_⟩
  rintro p ⟨x,y,z,hxyz,rfl⟩
  simpa only [mul_zero, sub_zero] using h 0 x y z le_rfl hxyz

def sharpFloor (k : ℕ) : ℕ := if k = 7 then 243 else if k = 8 then 382 else 0

theorem minimum_case (hk : k = 7 ∨ k = 8) (hi : 1 ≤ i) (hi' : i ≤ 22) :
    sharpFloor k ≤ minimumTail k i ∧ (minimumTail k i = sharpFloor k ↔ i = 19) := by
  rcases hk with rfl | rfl <;> interval_cases i <;> decide

theorem first_large_endpoint (hk : k = 7 ∨ k = 8) :
    region 19 0 1 0 ∧ price k 19 0 1 0 = (sharpFloor k : ℝ) ∧ (costs 19 0 1 0).n = 3 := by
  rcases hk with rfl | rfl <;>
    norm_num [region, enlarged, window, stated_price, chi_seven, chi_eight, rx, ry, rz,
      entry, seven, eight, samples, costs, sharpFloor]

theorem sharp_floor (hk : k = 7 ∨ k = 8) :
    IsLeast {p : ℝ | ∃ i, 1 ≤ i ∧ i ≤ 22 ∧ ∃ x y z, region i x y z ∧ price k i x y z = p}
      (sharpFloor k : ℝ) := by
  have h := first_large_endpoint hk
  refine ⟨⟨19, by decide, by decide, 0, 1, 0, h.1, h.2.1⟩,?_⟩
  rintro p ⟨i,hi,hi',hp⟩
  exact (Nat.cast_le.mpr (minimum_case hk hi hi').1).trans ((exact_minima hk hi hi').2 hp)

/-- Use the actual sample count and row sums without needing a separate
scale hypothesis once the finite certificate has identified them. -/
theorem minima_of_data (hk : k = 7 ∨ k = 8) (hi : 1 ≤ i) (hi' : i ≤ 22)
    {m : ℕ} {R : Fin 3 → ℕ} (hm : m = samples i) (hR : R = sums k i) :
    IsLeast {p : ℝ | ∃ x y z, region i x y z ∧ exponent k m R (costs i x y z) = p}
      (minimumTail k i : ℝ) := by
  subst m R
  exact exact_minima hk hi hi'

/-- I1927. A uniform error d in each normalized scale inequality is paid
by P^(4096*C) when d log H ≤ C log P. This bound also allows H = 1. -/
theorem price_with_slack (hk : k = 7 ∨ k = 8) (hi : 1 ≤ i) (hi' : i ≤ 22)
    {d x y z H P C : ℝ} (hd : 0 ≤ d) (h : enlarged i d x y z)
    (hH : 1 ≤ H) (hP : 0 < P) (hC : d * Real.log H ≤ C * Real.log P) :
    H ^ (-price k i x y z) ≤ P ^ (4096*C) * H ^ (-(minimumTail k i : ℝ)) := by
  have hp := (tight hk hi hi').1 d x y z hd h
  have hr := mul_le_mul_of_nonneg_right hp (Real.log_nonneg hH)
  have h0 := zero_lt_one.trans_le hH
  rw [Real.rpow_def_of_pos h0, Real.rpow_def_of_pos hP, Real.rpow_def_of_pos h0,
    ← Real.exp_add, Real.exp_le_exp]
  linarith only [hr, hC]

#print axioms ledger
#print axioms tight
#print axioms exact_minima
#print axioms minimum_case
#print axioms first_large_endpoint
#print axioms sharp_floor
#print axioms minima_of_data
#print axioms price_with_slack
end PaperII.Finite78
