import YPowers

/-! Choose a single pair of powers for all slots, before the final
short-scale exponent. Include a freely imposed lower bound on b. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
namespace PaperII.YChart.Swap

private theorem precision_power (P : ℝ) (hP : 2 ≤ P) (k b : ℕ) (h : 23+k ≤ b) :
    8388608*(1/(P^b)^4) ≤ (P^k)⁻¹ := by
  have hp : 1 ≤ P := by linarith
  have h23 : 8388608 ≤ P^23 :=
    (show (8388608:ℝ) = 2^23 by norm_num).le.trans
      (pow_le_pow_left₀ (by norm_num) hP _)
  have hgoal : 8388608*P^k ≤ (P^b)^4 := by
    rw [← pow_mul]
    exact (mul_le_mul_of_nonneg_right h23 (by positivity)).trans
      ((pow_add P 23 k).ge.trans (pow_le_pow_right₀ hp (by omega)))
  rw [← one_div,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact hgoal

theorem power_choice (n k b₀ : ℕ) (hn : 3 ≤ n) :
    ∃ c b : ℕ, b₀ ≤ b ∧ ∀ l : ℕ, 12*b + 60*n ≤ l →
      ∀ P : ℝ, 2 ≤ P → ∀ {g r : ℕ} {K U : ℝ} {D : Five 4 → ℝ},
        1 ≤ K → 0 ≤ U → ComparisonBound 4 r K U D (P^g) → 5*g ≤ n →
        Powers K U (P^n) (P^c) (P^b) (P^l) (P^k)⁻¹ := by
  let b := b₀+100*n+k+23
  refine ⟨n*10,b,by unfold b;omega,?_⟩
  intro l hl P hP g r K U D hK hU hc hg
  have hp : 1 ≤ P := by linarith
  have h8 : 8 ≤ P^n := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hP 3
    exact (show (8:ℝ) = 2^3 by norm_num).le.trans (h.trans (pow_le_pow_right₀ hp hn))
  have hnB : (P^n)^100 ≤ P^b := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hp (by unfold b;omega)
  obtain ⟨hcond,hcb,hb⟩ := condition_model hK hU (one_le_pow₀ hp) hc
    (pow_le_pow_right₀ hp (by omega)) h8 hnB (pow_mul P n 10)
  refine ⟨h8,(pow_mul P n 10).ge,hnB,hcond,?_,by positivity,
    inv_le_one_of_one_le₀ (one_le_pow₀ hp),precision_power P hP k b (by unfold b;omega),
    hcb,hb,?_⟩
  · rw [← pow_mul]
    exact pow_le_pow_right₀ hp (by omega)
  · rw [← pow_mul]
    exact pow_le_pow_right₀ hp (by omega)

#print axioms precision_power
#print axioms power_choice
end PaperII.YChart.Swap
