import YSteps
import YAxes

noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel diagonalState)
open PaperII.AChart (Model AxisBounds)
open PaperII.AChart.Triangular
open PaperII.AChart.Central
open scoped Classical
namespace PaperII.YChart

variable {B L H U V W σ w s ε : ℝ} {p : Gp}

variable {Q R x y : ℝ}

theorem large_ratio (hb : 8 ≤ B) (hh : 1 ≤ H) (hs : Step H Q s)
    (hw : |w| = s) (hx : U ≤ 4*(H*|x|)) (hy : V ≤ 4*(H*|y|))
    (hv : 1 ≤ V) (hr : B^8*Q*H ≤ U*V) :
    2*B^2 ≤ |w*x*y| := by
  have b : 1 ≤ B := by linarith
  have h := zero_lt_one.trans_le hh
  have hq := pos_of_mul_pos_left (h.trans_le hs.lo) hs.pos.le
  have q : 0 < Q := by linarith
  have h₈ : 64*B^2 ≤ B^8 := calc
    _ ≤ B^2*B^2 := mul_le_mul_of_nonneg_right
      ((by norm_num : (64:ℝ) ≤ 8^2).trans (pow_le_pow_left₀ (by norm_num) hb _)) (sq_nonneg _)
    _ = B^4 := by ring
    _ ≤ _ := pow_le_pow_right₀ b (by decide)
  rw [abs_mul,abs_mul,hw]
  apply le_of_mul_le_mul_right _ (show 0 < 32*Q*H by positivity)
  calc
    _ = 64*B^2*Q*H := by ring
    _ ≤ B^8*Q*H := by gcongr
    _ ≤ U*V := hr
    _ ≤ 4*(H*|x|)*(4*(H*|y|)) := mul_le_mul hx hy (zero_le_one.trans hv) (by positivity)
    _ = H*(16*H*|x| * |y|) := by ring
    _ ≤ (2*Q*s)*(16*H*|x| * |y|) :=
      mul_le_mul_of_nonneg_right hs.lo (by positivity)
    _ = _ := by ring

theorem small_ratio (hb : 8 ≤ B) (hh : 1 ≤ H) (hs : Step H Q s)
    (hx : Width H U x) (hy : Width H V y)
    (hr : U*V ≤ R*H) (hq : B^8*R ≤ Q) :
    2*(s*|x| * |y|) ≤ B⁻¹ := by
  have b : 1 ≤ B := by linarith
  have h := zero_lt_one.trans_le hh
  have hq' := pos_of_mul_pos_left (h.trans_le hs.lo) hs.pos.le
  have q : 0 < Q := by linarith
  have r := pos_of_mul_pos_left (lt_of_lt_of_le
    (zero_lt_one.trans_le (one_le_mul_of_one_le_of_one_le hx.base hy.base)) hr) h.le
  have e : 8*B ≤ B^8 := calc
    _ ≤ B*B := by gcongr
    _ = B^2 := by ring
    _ ≤ _ := pow_le_pow_right₀ b (by decide)
  rw [← one_div,le_div_iff₀ (by positivity) ]
  apply le_of_mul_le_mul_left _ (show 0 < Q*H by positivity)
  calc
    _ = (Q*s)*(2*B*H*|x| * |y|) := by ring
    _ ≤ (4*H)*(2*B*H*|x| * |y|) := mul_le_mul_of_nonneg_right hs.hi (by positivity)
    _ = 8*B*((H*|x|)*(H*|y|)) := by ring
    _ ≤ 8*B*(U*V) := mul_le_mul_of_nonneg_left
      (mul_le_mul hx.low hy.low (by positivity) (zero_le_one.trans hx.base)) (by positivity)
    _ ≤ 8*B*(R*H) := mul_le_mul_of_nonneg_left hr (by positivity)
    _ = 8*B*R*H := by ring
    _ ≤ Q*H := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right e r.le).trans hq) h.le
    _ = _ := by ring

theorem small_div (hb : 8 ≤ B) (hy : 2*B^2 ≤ |y|) (hx : |x| ≤ 2*B) :
    |x/y| ≤ B⁻¹ := by
  have h : 0 < |y| := lt_of_lt_of_le (by positivity) hy
  rw [abs_div,← one_div,div_le_div_iff₀ h (by positivity),one_mul]
  nlinarith

#print axioms large_ratio
#print axioms small_ratio
#print axioms small_div
end PaperII.YChart

