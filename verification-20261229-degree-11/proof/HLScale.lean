import HLScaleProof

/-! II1592 onward. Case 19 gives the unique minimizing chart. Its
minimum is attained at the logarithmic vertex (0,1), padded by zero. -/
noncomputable section
namespace PaperII.Finite11
open Finite78 (samples costs region enlarged window exponent)

variable {i : ℕ}

theorem exact_minima (hi : 1 ≤ i) (hi' : i ≤ 22) :
    IsLeast {p : ℝ | ∃ x y z, region i x y z ∧ price i x y z = p} (minimumTail i : ℝ) := by
  obtain ⟨h,ha⟩ := tight hi hi'
  refine ⟨ha,?_⟩
  rintro p ⟨x,y,z,hxyz,rfl⟩
  simpa only [mul_zero, sub_zero] using h 0 x y z le_rfl hxyz

theorem minima_of_data (hi : 1 ≤ i) (hi' : i ≤ 22)
    {m : ℕ} {R : Fin 3 → ℕ} (hm : m = samples i) (hR : R = sums i) :
    IsLeast {p : ℝ | ∃ x y z, region i x y z ∧ exponent 11 m R (costs i x y z) = p}
      (minimumTail i : ℝ) := by
  subst m R
  exact exact_minima hi hi'

theorem minimum_case (hi : 1 ≤ i) (hi' : i ≤ 22) :
    1139 ≤ minimumTail i ∧ (minimumTail i = 1139 ↔ i = 19) := by
  interval_cases i <;> decide

theorem case19 :
    sums 19 = ![420,434,1004] ∧ residue 19 = 994638 ∧
    (∀ x y z, price 19 x y z = 1136 + 572*x + 3*y) ∧
    region 19 0 1 0 ∧ price 19 0 1 0 = 1139 ∧ (costs 19 0 1 0).n = 3 ∧
    region 19 1 0 0 ∧ price 19 1 0 0 = 1708 := by
  have he := price_identity 19 (by decide) (by decide)
  refine ⟨rfl,rfl,he,?_⟩
  norm_num [he, affinePrice, region, enlarged, window, costs]

theorem case20 :
    sums 20 = ![361,481,1522] ∧ residue 20 = 732361 ∧
    (∀ x y z, price 20 x y z = 634*x + 1154*y + 633*z) ∧
    region 20 0 1 0 ∧ price 20 0 1 0 = 1154 ∧ (costs 20 0 1 0).n = 3 ∧
    region 20 1 0 1 ∧ price 20 1 0 1 = 1267 := by
  have he := price_identity 20 (by decide) (by decide)
  refine ⟨rfl,rfl,he,?_⟩
  norm_num [he, affinePrice, region, enlarged, window, costs]

theorem strict_budget : PaperI.chi 11 + 2 < 1139 := by decide

theorem sharp_floor :
    IsLeast {p : ℝ | ∃ i, 1 ≤ i ∧ i ≤ 22 ∧ ∃ x y z, region i x y z ∧ price i x y z = p}
      1139 := by
  refine ⟨⟨19, by decide, by decide, 0, 1, 0, case19.2.2.2.1, case19.2.2.2.2.1⟩,?_⟩
  rintro p ⟨j,hj,hj',hp⟩
  have hmin : (1139:ℝ) ≤ minimumTail j := by exact_mod_cast (minimum_case hj hj').1
  exact hmin.trans ((exact_minima hj hj').2 hp)

/-- In case 19 the excess over 1139 is
569x + 3(x+y−1), a sum of nonnegative terms. -/
theorem sharp_iff (hi : 1 ≤ i) (hi' : i ≤ 22) {x y z : ℝ} (h : region i x y z) :
    price i x y z = 1139 ↔ i = 19 ∧ x = 0 ∧ y = 1 ∧ z = 0 := by
  constructor
  · intro hp
    have h₁ : (minimumTail i : ℝ) ≤ 1139 :=
      (exact_minima hi hi').2 ⟨x,y,z,h,hp⟩
    have hi19 := (minimum_case hi hi').2.mp
      (Nat.le_antisymm (by exact_mod_cast h₁) (minimum_case hi hi').1)
    subst i
    rw [case19.2.2.1] at hp
    simp only [region, enlarged, window] at h
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    exact case19.2.2.2.2.1

/-- I1927. The same enlargement constant works for all cases, including H = 1. -/
theorem price_with_slack (hi : 1 ≤ i) (hi' : i ≤ 22)
    {d x y z H P C : ℝ} (hd : 0 ≤ d) (h : enlarged i d x y z)
    (hH : 1 ≤ H) (hP : 0 < P) (hC : d * Real.log H ≤ C * Real.log P) :
    H ^ (-price i x y z) ≤ P ^ (4096*C) * H ^ (-(minimumTail i : ℝ)) := by
  have hp := (tight hi hi').1 d x y z hd h
  have hr := mul_le_mul_of_nonneg_right hp (Real.log_nonneg hH)
  have h0 := zero_lt_one.trans_le hH
  rw [Real.rpow_def_of_pos h0, Real.rpow_def_of_pos hP, Real.rpow_def_of_pos h0,
    ← Real.exp_add, Real.exp_le_exp]
  linarith only [hr, hC]

#print axioms exact_minima
#print axioms minima_of_data
#print axioms minimum_case
#print axioms case19
#print axioms case20
#print axioms strict_budget
#print axioms sharp_floor
#print axioms sharp_iff
#print axioms price_with_slack
end PaperII.Finite11
end
