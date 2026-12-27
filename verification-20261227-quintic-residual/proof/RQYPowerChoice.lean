import RQYSComparison

/-! Uniform conditioning before the two comparison fractions are chosen.
The matrix-entry tolerance is independent of the final size parameter. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
namespace PaperII.RYChart.Swap

structure Powers (K U N C B L ε : ℝ) : Prop where
  n8 : 8 ≤ N
  nc : N^10 ≤ C
  nb : N^100 ≤ B
  cond : ∀ b, Conditioning b K U C B
  bl : B^12 ≤ L
  pos : 0 < ε
  unit : ε ≤ 1
  small : 8388608*(1/B^4) ≤ ε
  cb : C+1 ≤ B
  b8 : 8 ≤ B
  nl : N^60 ≤ L

variable {N C B K U : ℝ}

private theorem cond_scalars (hn : 8 ≤ N) (hb : N^100 ≤ B) (hc : C = N^10) :
    1 ≤ C ∧ N ≤ C ∧ N^4 ≤ C ∧ N+N^2 ≤ C ∧ 8*N^2 ≤ B^2 ∧
    C^3 ≤ B ∧ 4*C^6 ≤ B ∧ 256 ≤ B ∧ C+1 ≤ B := by
  subst C
  have h1 : 1 ≤ N := by linarith
  have hp : 0 < N := by linarith
  have hg (i : ℕ) (hi : i ≤ 100) : N^i ≤ B := (pow_le_pow_right₀ h1 hi).trans hb
  have h10 : N ≤ N^10 := by simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1 ≤ 10 by decide)
  have h3 : 256 ≤ B := ((by norm_num : (256:ℝ) ≤ 8^3).trans
    (pow_le_pow_left₀ (by norm_num) hn 3)).trans (hg 3 (by decide))
  refine ⟨one_le_pow₀ h1,h10,pow_le_pow_right₀ h1 (by decide),?_,?_,?_,?_,h3,?_⟩
  · refine le_trans ?_ (pow_le_pow_right₀ h1 (show 3 ≤ 10 by decide))
    nlinarith only [hn,mul_le_mul_of_nonneg_right hn hp.le,
      mul_le_mul_of_nonneg_right hn (sq_nonneg N)]
  · refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (hg 2 (by decide)) 2)
    nlinarith only [mul_le_mul_of_nonneg_right
      (show 8 ≤ N^2 by nlinarith) (sq_nonneg N)]
  · rw [← pow_mul]
    exact hg _ (by decide)
  · rw [← pow_mul]
    refine le_trans ?_ (hg 61 (by decide))
    rw [pow_succ' N 60]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · refine le_trans ?_ (hg 11 (by decide))
    rw [pow_succ']
    linarith only [mul_le_mul_of_nonneg_right hn (show 0 ≤ N^10 by positivity),h10,hn]

theorem condition_model {r : ℕ} {D : Five 5 → ℝ} {M : ℝ}
    (hK : 1 ≤ K) (hU : 0 ≤ U) (hM : 1 ≤ M)
    (hc : ComparisonBound 5 r K U D M) (hN : M ≤ N)
    (hn : 8 ≤ N) (hb : N^100 ≤ B) (hC : C = N^10) :
    (∀ b, Conditioning b K U C B) ∧ C+1 ≤ B ∧ 8 ≤ B := by
  obtain ⟨h1,h₂,h4,h₃,hs,hc3,hc6,hb',hcb⟩ := cond_scalars hn hb hC
  have hu : U ≤ N := (show U ≤ M by linarith only [hc.comparison,hM]).trans hN
  refine ⟨?_,hcb,by linarith only [hb']⟩
  intro b
  refine ⟨hK,hU,h1,hu.trans h₂,(pow_le_pow_left₀ hU hu 4).trans h4,?_,?_,hc3,hc6,hb'⟩
  · have hbound := (hc.speed b).trans hN
    exact (add_le_add hbound (pow_le_pow_left₀ (by positivity) hbound 2)).trans h₃
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU hu 2) (by norm_num)).trans hs

#print axioms cond_scalars
#print axioms condition_model
end PaperII.RYChart.Swap
end

/-! Choose a single pair of powers for all slots, before the final
short-scale exponent. Include a freely imposed lower bound on b. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
namespace PaperII.RYChart.Swap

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
      ∀ P : ℝ, 2 ≤ P → ∀ {g r : ℕ} {K U : ℝ} {D : Five 5 → ℝ},
        1 ≤ K → 0 ≤ U → ComparisonBound 5 r K U D (P^g) → 5*g ≤ n →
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
end PaperII.RYChart.Swap
end
