import DThreshold
import DAnchorTransfer

/-! I1516–1525 and I1541–1550. Recover the initial unmodified rate
bounds from displacements, even in the presence of gauge cancellation. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.DChart

variable {B H σ u w : ℝ} {a : Gp} {v : Fin 3 → ℝ}

theorem spacing_bounds (hB : 8 ≤ B) (hH : B^24 ≤ H) (r : Row) :
    0 < stepSize B H r ∧ stepSize B H r ≤ H/B^4 := by
  have h : 0 < H := lt_of_lt_of_le (by positivity) hH
  have hs (n : ℕ) (hn : 4 ≤ n) : 0 < H/B^n ∧ H/B^n ≤ H/B^4 :=
    ⟨by positivity,div_le_div_of_nonneg_left h.le (by positivity)
      (pow_le_pow_right₀ (by linarith) hn)⟩
  cases r <;> simp only [stepSize] <;> apply hs <;> decide

theorem abs_signed {x : ℝ} (hs : σ*σ = 1) (hx : 0 ≤ x) : |σ*x| = x := by
  have h : |σ| = 1 := by nlinarith [sq_abs σ,abs_nonneg σ]
  rw [abs_mul,h,one_mul,abs_of_nonneg hx]

theorem short_enough {U : ℝ} (hB : 8 ≤ B) (hH : B^24 ≤ H) (hs : σ*σ = 1)
    (hU : |U| ≤ B) (r : Row) :
    stepSize B H r * 4 ≤ H/2 ∧ 8*|σ*stepSize B H r| *U^2 ≤ B⁻¹*H := by
  have h : 0 < H := lt_of_lt_of_le (by positivity) hH
  obtain ⟨h0,hd⟩ := spacing_bounds hB hH r
  have h4 : 8 ≤ B^4 := hB.trans (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ B) (by decide : 1 ≤ 4))
  rw [abs_signed hs h0.le]
  constructor
  · have ht := hd.trans (div_le_div_of_nonneg_left h.le (by norm_num) h4)
    linarith
  · have h2 : U^2 ≤ B^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hU 2
    calc
      _ ≤ B*(H/B^4)*B^2 := by gcongr
      _ = B⁻¹*H := by field_simp; ring

theorem Span.bounds {x : ℝ} (h : Span B H x u) (hB : 8 ≤ B) (hH : B^24 ≤ H)
    (hx : |x| ≤ B) :
    0 ≤ u ∧ u ≤ B^24*H ∧ max 1 u ≤ B^24*H := by
  have h1 : 1 ≤ B := by linarith
  have hh : 1 ≤ B^24 := one_le_pow₀ h1
  have hp := hh.trans hH
  have hu : u ≤ B^24*H := calc
    _ ≤ B*(H*B) := h.hi.trans (by gcongr)
    _ = B^2*H := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by decide)) (by positivity)
  exact ⟨le_trans (by positivity) h.lo,hu,max_le (one_le_mul_of_one_le_of_one_le hh hp) hu⟩

theorem Span.large {x : ℝ} (h : Span B H x u) (hB : 8 ≤ B) (hH : B^24 ≤ H)
    (hx : 1 ≤ B*|x|) : B^20 ≤ u ∧ H ≤ B^24 * max 1 u := by
  have h1 : 1 ≤ B := by linarith
  have hh : 1 ≤ H := (one_le_pow₀ h1).trans hH
  have ht : H ≤ B*u := calc
    _ ≤ H*(B*|x|) := le_mul_of_one_le_right (by positivity) hx
    _ = B*(H*|x|) := by ring
    _ ≤ _ := by gcongr; exact h.lo
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < B by linarith)
    rw [← pow_succ']
    exact (pow_le_pow_right₀ h1 (by decide : 21 ≤ 24)).trans (hH.trans ht)
  · have hu : 0 ≤ u := le_trans (by positivity) h.lo
    exact ht.trans (mul_le_mul (by simpa using pow_le_pow_right₀ h1 (by decide : 1 ≤ 24))
      (le_max_right _ _) hu (by positivity))

#print axioms spacing_bounds
#print axioms abs_signed
#print axioms short_enough
#print axioms Span.bounds
#print axioms Span.large
end PaperII.DChart
