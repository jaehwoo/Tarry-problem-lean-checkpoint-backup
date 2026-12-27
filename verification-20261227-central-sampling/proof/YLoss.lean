import YGroup
import YLog
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.AChart.Central
open scoped Classical ENNReal
namespace PaperII.YChart

open PaperII.Quartic (lg budget lg_one budget_ge)

theorem physical_loss (E N : ℝ) (n c e : ℕ) :
    ∃ s : ℕ, ∀ {P H d B L A Z C : ℝ}, 2 ≤ P → 0 < d → d ≤ 1 →
      1 ≤ H → H ≤ P^e/d → 1 ≤ B → B ≤ P^n → 1 ≤ L → L ≤ A → A ≤ B →
      Z ≤ B → 0 ≤ C → C ≤ P^c →
      N * (5 * (logFactor B L H)^4) *
        (P^E*C^6 * ((max A Z)^9 * (H^36)⁻¹)) ≤
      (budget P d)^s * H^(-(36:ℝ)) := by
  obtain ⟨b,hb⟩ := log_bound n e
  obtain ⟨x,hx⟩ := pow_unbounded_of_one_lt (N*5) (by norm_num : (1:ℝ) < 2)
  obtain ⟨y,hy⟩ := exists_nat_ge E
  refine ⟨(x+b*4)+(y+c*6+n*9),?_⟩
  intro P H d B L A Z C hP hd hd' hh hH hB hb' hL ha ha' hz' hC hc
  have hp : 1 ≤ P := by linarith
  have hq := budget_ge hP hd hd'
  have hQ := hp.trans hq
  have hx' := hx.le.trans (pow_le_pow_left₀ (by norm_num) (hP.trans hq) _)
  have hy' := (Real.rpow_le_rpow_of_exponent_le hp hy).trans
    ((Real.rpow_natCast P y).le.trans (pow_le_pow_left₀ (by linarith) hq _))
  have hc' := hc.trans (pow_le_pow_left₀ (by linarith) hq _)
  have hz := (max_le ha' hz').trans (hb'.trans (pow_le_pow_left₀ (by linarith) hq _))
  have hA : 0 ≤ max A Z := zero_le_one.trans (hL.trans (ha.trans (le_max_left _ _)))
  obtain ⟨h0,hle⟩ := hb hP hd hd' hh hH hB hb' hL (ha.trans ha')
  rw [← mul_assoc N,Real.rpow_neg (by linarith),show H^(36:ℝ) = H^(36:ℕ) by norm_cast]
  calc
    _ ≤ (budget P d)^x * ((budget P d)^b)^4 *
        ((budget P d)^y * ((budget P d)^c)^6 * (((budget P d)^n)^9 * (H^36)⁻¹)) := by gcongr
    _ = _ := by rw [pow_add,pow_add,pow_add,pow_add,pow_mul (budget P d) b,pow_mul (budget P d) c,pow_mul (budget P d) n];ring

#print axioms physical_loss

end PaperII.YChart

