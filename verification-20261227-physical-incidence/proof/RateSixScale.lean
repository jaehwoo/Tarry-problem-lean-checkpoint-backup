import RateSixData
/-! II5072–5081. Choose one top rate for all labels. The upper range may
be any real T ≥ 1. Every positive dyadic down to arbitrarily small rates
has an exact index. The zero branch has none. -/
noncomputable section
namespace PaperII.RateSix

theorem rate_index {T : ℝ} (hT : 1 ≤ T) :
    ∃ V : ℝ, 1 ≤ V ∧ V ≤ T ∧ T < 2*V ∧
      (∀ z : ℤ, (2:ℝ)^z ≤ T → ∃ r : ℕ, (2:ℝ)^z = V * factor (-1) r) ∧
      (∀ r : ℕ, 0 < V * factor (-1) r) := by
  have h : (1:ℝ) < 2 := by norm_num
  obtain ⟨m,hm,hm'⟩ := exists_nat_pow_near hT h
  rw [pow_succ,mul_comm] at hm'
  refine ⟨(2:ℝ)^m, one_le_pow₀ h.le,hm,hm',?_,fun r => mul_pos (by positivity) (factor_pos _ _)⟩
  intro z hz
  have hz' : (2:ℝ)^z < (2:ℝ)^((m:ℤ)+1) := by
    rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast,zpow_one,mul_comm]
    exact hz.trans_lt hm'
  have hz'' := (zpow_lt_zpow_iff_right₀ h).mp hz'
  let r := ((m:ℤ)-z).toNat
  have he : z = (m:ℤ)-(r:ℤ) := by unfold r; omega
  refine ⟨r,?_⟩
  unfold factor
  calc
    _ = (2:ℝ)^((m:ℤ)-(r:ℤ)) := congrArg (fun a : ℤ => (2:ℝ)^a) he
    _ = _ := by
      rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast,zpow_natCast,
        Real.rpow_neg (by positivity), Real.rpow_one,div_eq_mul_inv]

theorem rate_tail {V ν : ℝ} (r n t : ℕ) (h : ν = V * factor (-1) r) :
    V * tail r n t = ν * ((2:ℝ)^n)^(-(513/4:ℝ)) * ((2:ℝ)^t)^(-(1/4:ℝ)) := by
  rw [h]
  unfold tail factor
  ring

#print axioms rate_index
#print axioms rate_tail
end PaperII.RateSix
