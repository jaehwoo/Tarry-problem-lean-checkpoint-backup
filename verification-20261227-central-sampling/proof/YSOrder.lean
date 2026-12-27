import YSPropagator

/-! I1643–1658. Explicit polynomial comparison fractions chosen before x.
The two tests include the common endpoint and permit a smaller time
step within a fixed factor by absorbing that factor into conditioning. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
namespace PaperII.YChart.Swap

def localX (θ x : ℝ) := max 1 (θ^2*x)
def budget (ρ σ θ : ℝ) := ρ/σ + θ*ρ + θ^2*ρ*(1+ρ)

def thetaQ (B : ℝ) := 1/B^9
def cutoff (B : ℝ) := B^27
def thetaR (B : ℝ) := 1/B^18

variable {B x ρ σ θ : ℝ}

theorem order_Q (hB : 8 ≤ B) (hx : cutoff B ≤ x) :
    0 < thetaQ B ∧ localX (thetaQ B) x = (thetaQ B)^2*x ∧
    1/((thetaQ B)^2*x) ≤ 1/B^9 := by
  have hp : 0 < B := by linarith
  have hpos : 0 < thetaQ B := by unfold thetaQ;positivity
  have hl : B^9 ≤ (thetaQ B)^2*x := by
    calc
      _ = (thetaQ B)^2 * cutoff B := by unfold thetaQ cutoff; field_simp;ring
      _ ≤ _ := by gcongr
  have h1 : 1 ≤ B^9 := one_le_pow₀ (by linarith)
  exact ⟨hpos,max_eq_right (h1.trans hl),one_div_le_one_div_of_le (by positivity) hl⟩

theorem order_R (hB : 8 ≤ B) (hx : x ≤ cutoff B) :
    0 < thetaR B ∧ thetaR B ≤ thetaQ B ∧ localX (thetaR B) x = 1 ∧
    (thetaR B)^2*x ≤ 1/B^9 := by
  have hp : 0 < B := by linarith
  have hpos : 0 < thetaR B := by unfold thetaR;positivity
  have hl : (thetaR B)^2*x ≤ 1/B^9 := by
    calc
      _ ≤ (thetaR B)^2 * cutoff B := by gcongr
      _ = _ := by unfold thetaR cutoff; field_simp;ring
  have h1 : 1 ≤ B^9 := one_le_pow₀ (by linarith)
  have hθ : thetaR B ≤ thetaQ B :=
    one_div_le_one_div_of_le (by positivity : 0 < B^9)
      (pow_le_pow_right₀ (by linarith) (by norm_num : 9 ≤ (18:ℕ)))
  exact ⟨hpos,hθ,max_eq_left (hl.trans (one_div_le_one_div_of_le
    (by norm_num) h1 |>.trans_eq (by norm_num))),hl⟩

theorem order_budget (hB : 8 ≤ B) (hr : 0 ≤ ρ) (hρ : ρ ≤ B)
    (hs : B^9 ≤ σ) (hp : 0 ≤ θ) (ht : θ ≤ thetaQ B) :
    budget ρ σ θ + θ + 1/B^9 ≤ 1/B^6 := by
  have h1 : 1 ≤ B := by linarith
  have h : 0 < B := by linarith
  have h9 : 1 ≤ B^9 := one_le_pow₀ h1
  have hB9 : B ≤ B^9 := le_self_pow₀ h1 (by norm_num)
  have hθ : θ ≤ 1/B^9 := ht
  have hfirst : ρ/σ ≤ B/B^9 := by gcongr
  have hsecond : θ*ρ ≤ B/B^9 :=
    (mul_le_mul hθ hρ hr (by positivity)).trans_eq (by ring)
  have hthird : θ^2*ρ*(1+ρ) ≤ 2*(B/B^9) := by
    calc
      _ ≤ (1/B^9)^2*B*(2*B) := by gcongr;linarith
      _ = 2*(B/B^9)*(B/B^9) := by ring
      _ ≤ 2*(B/B^9)*1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (div_le_one (by positivity)).mpr hB9
      _ = _ := mul_one _
  have hother : 1/B^9 ≤ B/B^9 := by gcongr
  calc
    _ ≤ 6*(B/B^9) := by unfold budget;linarith
    _ ≤ _ := by
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      have hk : 6 ≤ B^2 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ B^7)]

#print axioms order_Q
#print axioms order_R
#print axioms order_budget
end PaperII.YChart.Swap

