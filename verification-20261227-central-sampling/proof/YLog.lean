import YFrames
import QuarticLog
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.AChart.Central
open scoped Classical ENNReal
namespace PaperII.YChart

open PaperII.Quartic (lg budget lg_one budget_ge)

theorem log_bound (n e : ℕ) :
    ∃ b : ℕ, ∀ {P H d B L : ℝ}, 2 ≤ P → 0 < d → d ≤ 1 →
      1 ≤ H → H ≤ P^e/d → 1 ≤ B → B ≤ P^n → 1 ≤ L → L ≤ B →
      0 ≤ logFactor B L H ∧ logFactor B L H ≤ (budget P d)^b := by
  let D := 4*(n:ℝ)+e+2
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt (D / Real.log 2 + 1) (by norm_num : (1:ℝ) < 2)
  refine ⟨b+1,?_⟩
  intro P H d B L hP hd hd' hh hH hB hb' hL hl
  have hp : 0 < P := by linarith
  have hp' := Real.log_nonneg (by linarith : 1 ≤ P)
  have hdi := Real.log_nonneg ((one_le_inv₀ hd).mpr hd')
  have hg := lg_one hP hd hd'
  have h1 : 0 < lg P d := zero_lt_one.trans_le hg
  have hbp := hP.trans (budget_ge hP hd hd')
  have hl' : 1+L ≤ P*B := by
    linarith only [mul_le_mul_of_nonneg_right hP (zero_le_one.trans hB),hl,hB]
  have hlogB := Real.log_le_log (by positivity) hb'
  have hlogH := Real.log_le_log (by positivity) hH
  have hlogL := Real.log_le_log (by positivity) hl'
  rw [Real.log_pow] at hlogB
  rw [div_eq_mul_inv,Real.log_mul (by positivity) (by positivity),Real.log_pow] at hlogH
  rw [Real.log_mul (by positivity) (by positivity)] at hlogL
  have hlog : 3*Real.log B+Real.log H+Real.log (1+L) ≤ D*lg P d := by
    unfold D lg
    linarith only [hlogB,hlogH,hlogL, hp',hdi,
      show 0 ≤ (n:ℝ)*Real.log d⁻¹ by positivity,
      show 0 ≤ (e:ℝ)*Real.log d⁻¹ by positivity,
      Nat.cast_nonneg (α:=ℝ) e,Nat.cast_nonneg (α:=ℝ) n]
  constructor
  · unfold logFactor
    have hb0 := Real.log_nonneg hB
    have hh0 := Real.log_nonneg hh
    have hl0 := Real.log_nonneg (show 1 ≤ 1+L by linarith)
    positivity
  calc
    _ ≤ D*lg P d / Real.log 2 + lg P d := add_le_add
      (div_le_div_of_nonneg_right hlog h₂.le) hg
    _ = (D / Real.log 2+1)*lg P d := by ring
    _ ≤ (budget P d)^b*budget P d := mul_le_mul
      (hb.le.trans (pow_le_pow_left₀ (by norm_num) hbp _))
      (le_mul_of_one_le_left h1.le (by linarith)) h1.le (pow_nonneg (by linarith) _)
    _ = _ := (pow_succ _ _).symm

#print axioms log_bound

end PaperII.YChart

