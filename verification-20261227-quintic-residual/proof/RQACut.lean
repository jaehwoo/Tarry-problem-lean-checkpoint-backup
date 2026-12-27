import RQTStop

/-! I1589 and II1228–1273. Fix the rank window first, then make the terminal
cutoff and the correction error small for the A pivot. -/
noncomputable section
open PaperI PaperI.ChartSelection PaperI.GlobalChart PaperI.FittedRateErrorStage
namespace PaperII.RAChart

theorem choose_cutoff (n : ℕ) : ∃ d₀ : ℕ, ∀ d ≥ d₀,
    ∀ P : ℝ, 2 ≤ P → (P^d)⁻¹ ≤ (margin 5 (P^n))^4 / 4096 := by
  obtain ⟨q,_,hq⟩ := mode_floor_power 5 n 0
  refine ⟨q*4+12, fun d hd P hP => ?_⟩
  have hp : 1 ≤ P := by linarith
  have hk : 1 ≤ P^n := one_le_pow₀ hp
  have hl := hq P hP
  simp only [modeFloor, le_min_iff] at hl
  have hm : (P^q)⁻¹ ≤ margin 5 (P^n) := hl.2.2.2.2.trans
    (mul_le_of_le_one_left (margin_pos 5 hk).le (inv_le_one_of_one_le₀ hk))
  refine (inv_anti₀ (by positivity) (pow_le_pow_right₀ hp hd)).trans ?_
  rw [pow_add, pow_mul, mul_inv, ← inv_pow, div_eq_mul_inv]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hm 4) (inv_anti₀ (by norm_num)
    ((by norm_num : (4096:ℝ) ≤ 2^12).trans (pow_le_pow_left₀ (by norm_num) hP 12)))
      (by positivity) (by positivity)

variable {u b : ℝ}

theorem terminal_accuracy (hu : 0 < u) (hu' : u ≤ 1/4) (hb : 0 < b)
    (hcut : b ≤ u^4/4096) :
    let M := u^2/8
    0 < M ∧ M ≤ u/8 ∧ 64*b ≤ M^2 ∧ b ≤ M ∧ b/2*u ≤ M := by
  intro M
  have hM : 0 < M := by unfold M; positivity
  have hMu : M ≤ u/8 := by unfold M; nlinarith
  have hMb : 64*b ≤ M^2 := by unfold M; nlinarith only [hcut]
  have hb' : b ≤ M := by nlinarith
  exact ⟨hM,hMu,hMb,hb',(mul_le_of_le_one_right (by positivity)
    (show u ≤ 1 by linarith) : b/2*u ≤ b/2).trans (by linarith)⟩

theorem first_pivot_size {A E V : ℝ}
    (hu : 0 < u) (he : u ≤ |E|) (ha : u/4 ≤ |V|)
    (hfit : |A/E-V| ≤ u/8) : u^2/8 ≤ |A| := by
  have h₁ := (abs_sub_abs_le_abs_sub V (A/E)).trans_eq (abs_sub_comm _ _)
  have h₂ : u/8 ≤ |A/E| := by linarith only [h₁,hfit,ha]
  rw [abs_div,le_div_iff₀ (hu.trans_le he)] at h₂
  linarith only [(mul_le_mul_of_nonneg_left he (show 0 ≤ u/8 by positivity)).trans h₂]

#print axioms choose_cutoff
#print axioms terminal_accuracy
#print axioms first_pivot_size

end PaperII.RAChart
end
