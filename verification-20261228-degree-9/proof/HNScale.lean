import HNScaleProof

/-! II1578–1590. The least affine exponent occurs in case 20 at the
opposite vertex from the degree-eight minimum of the same case. -/
noncomputable section
namespace PaperII.Finite9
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
    IsLeast {p : ℝ | ∃ x y z, region i x y z ∧ exponent 9 m R (costs i x y z) = p}
      (minimumTail i : ℝ) := by
  subst m R
  exact exact_minima hi hi'

theorem minimum_case (hi : 1 ≤ i) (hi' : i ≤ 22) :
    518 ≤ minimumTail i ∧ (minimumTail i = 518 ↔ i = 20) := by
  interval_cases i <;> decide

theorem case20 :
    sums 20 = ![182,251,835] ∧ residue 20 = 531495 ∧
    (∀ x y z, price 20 x y z = 307*x + 551*y + 211*z) ∧
    region 20 1 0 1 ∧ price 20 1 0 1 = 518 ∧ (costs 20 1 0 1).n = 6 ∧
    region 20 0 1 0 ∧ price 20 0 1 0 = 551 := by
  have he := price_identity 20 (by decide) (by decide)
  refine ⟨rfl,rfl,he,?_⟩
  norm_num [he, affinePrice, region, enlarged, window, costs]

theorem sharp_floor :
    IsLeast {p : ℝ | ∃ i, 1 ≤ i ∧ i ≤ 22 ∧ ∃ x y z, region i x y z ∧ price i x y z = p}
      518 := by
  refine ⟨⟨20, by decide, by decide, 1, 0, 1, case20.2.2.2.1, case20.2.2.2.2.1⟩,?_⟩
  rintro p ⟨j,hj,hj',hp⟩
  have hmin : (518:ℝ) ≤ minimumTail j := by exact_mod_cast (minimum_case hj hj').1
  exact hmin.trans ((exact_minima hj hj').2 hp)

/-- In case 20 the excess over 518 is
307(x+y−1) + 211(y+z−1) + 33y, a sum of nonnegative terms. -/
theorem sharp_iff (hi : 1 ≤ i) (hi' : i ≤ 22) {x y z : ℝ} (h : region i x y z) :
    price i x y z = 518 ↔ i = 20 ∧ x = 1 ∧ y = 0 ∧ z = 1 := by
  constructor
  · intro hp
    have h₁ : (minimumTail i : ℝ) ≤ 518 :=
      (exact_minima hi hi').2 ⟨x,y,z,h,hp⟩
    have hi20 := (minimum_case hi hi').2.mp
      (Nat.le_antisymm (by exact_mod_cast h₁) (minimum_case hi hi').1)
    subst i
    rw [case20.2.2.1] at hp
    simp only [region, enlarged, window] at h
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    exact case20.2.2.2.2.1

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
#print axioms case20
#print axioms sharp_floor
#print axioms sharp_iff
#print axioms price_with_slack
end PaperII.Finite9
end
