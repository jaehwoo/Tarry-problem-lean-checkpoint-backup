import YSComparison
import ACompare

/-! Keep signed coordinates. The near-unit comparisons in Axes
allow either sign of the three input rates and the signed step. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.AChart (AxisBounds Model signed_threshold)
open PaperII.DChart (Span)
open scoped Classical
namespace PaperII.YChart.Swap

variable {B C θ H V W w β X Y Z f u m a : ℝ}

theorem multiply_axes {n k : ℕ} (hp : 1 ≤ B) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hx : AxisBounds (B^n) X f) (hy : AxisBounds (B^k) Y u) :
    AxisBounds (B^(n+k)) (X*Y) (f*u) := by
  constructor
  · exact (mul_le_mul hx.1 hy.1 hY (by positivity)).trans_eq (by rw [pow_add,abs_mul];ring)
  · rw [abs_mul]
    exact (mul_le_mul hx.2 hy.2 (abs_nonneg _) (by positivity)).trans_eq (by rw [pow_add];ring)

theorem widen_axes {n k : ℕ} (hp : 1 ≤ B) (hX : 0 ≤ X) (hk : n ≤ k)
    (hx : AxisBounds (B^n) X f) : AxisBounds (B^k) X f :=
  ⟨hx.1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp hk) (abs_nonneg _)),
   hx.2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp hk) hX)⟩

theorem step_axis (hp : 256 ≤ B) (hX : 0 ≤ X)
    (ht : 0 < θ) (ht' : θ ≤ 1) (hl : 1/B^18 ≤ θ)
    (hx : |f| ≤ B*(θ*X)) (hx' : θ*X ≤ B*|f|) :
    AxisBounds (B^19) X f := by
  have hb : 1 ≤ B := by linarith
  constructor
  · calc
      _ = B^18*(1/B^18*X) := by field_simp
      _ ≤ B^18*(θ*X) := by gcongr
      _ ≤ B^18*(B*|f|) := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ B*(θ*X) := hx
      _ ≤ B^19*(1*X) := by
        have h : B ≤ B^19 := le_self_pow₀ hb (by norm_num)
        gcongr
      _ = _ := by rw [one_mul]

theorem near_axis {n : ℕ} (hp : 256 ≤ B)
    (hx : AxisBounds (B^n) X f) (hu : u ≠ 0) (h : |f/u-1| ≤ 1/B^7) :
    AxisBounds (B^(n+1)) X u := by
  have h1 : 1 ≤ B := by linarith
  have hb : 1/B^7 ≤ 1/2 := one_div_le_one_div_of_le (by norm_num)
    ((by linarith : 2 ≤ B).trans (le_self_pow₀ h1 (by norm_num)))
  have hq := abs_le.mp (h.trans hb)
  have hfu := (div_le_iff₀ (abs_pos.mpr hu)).mp (show |f| / |u| ≤ B by
    rw [← abs_div,abs_le];constructor <;> linarith)
  have hf := le_abs_self (f/u)
  rw [abs_div] at hf
  have huf := (le_div_iff₀ (abs_pos.mpr hu)).mp (show (1:ℝ)/2 ≤ |f|/|u| by linarith)
  have huf' : |u| ≤ B*|f| := by
    linarith only [huf,mul_le_mul_of_nonneg_right hp (abs_nonneg f),abs_nonneg f]
  constructor
  · exact hx.1.trans ((mul_le_mul_of_nonneg_left hfu (by positivity : 0 ≤ B^n)).trans_eq
      (by rw [pow_succ,mul_assoc]))
  · exact huf'.trans ((mul_le_mul_of_nonneg_left hx.2 (by linarith : 0 ≤ B)).trans_eq
      (by rw [pow_succ];ring))

#print axioms multiply_axes
#print axioms widen_axes
#print axioms step_axis
#print axioms near_axis

end PaperII.YChart.Swap
