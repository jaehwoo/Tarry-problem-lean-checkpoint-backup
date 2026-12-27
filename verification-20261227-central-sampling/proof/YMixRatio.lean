import YCalibrated
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel diagonalState)
open PaperII.AChart (Model AxisBounds)
open PaperII.AChart.Triangular
open PaperII.AChart.Central
open scoped Classical
namespace PaperII.YChart

variable {B L H U V W σ w s ε : ℝ} {p : Gp}

variable {M x y : ℝ}
theorem mixed_side (hh : 1 ≤ H) (hb : 8 ≤ B) (hl : 8 ≤ L) (hm : 1 ≤ M)
    (t : Step H (L*B^18) s) (hw : |w| = s)
    (hx : H*|x| ≤ 2*M) (hy : 1 ≤ B*|y|) :
    |w*x/(M/(L*B^8)*y)| ≤ B⁻¹ := by
  have b : 1 ≤ B := by linarith
  have h := zero_lt_one.trans_le hh
  have hp := pos_of_mul_pos_right (zero_lt_one.trans_le hy) (by linarith : 0 ≤ B)
  have hc : 8*B^2*B^8 ≤ B^18 := calc
    _ ≤ B*B^2*B^8 := by gcongr
    _ = B^11 := by ring
    _ ≤ _ := pow_le_pow_right₀ b (by decide)
  have hs := t.pos
  have hh' : s*|x| *B^2 ≤ M/(L*B^8) := by
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (show 0 < 8*H by positivity)
    calc
      _ = 8*B^2*B^8*(L*s*(H*|x|)) := by ring
      _ ≤ B^18*(L*s*(H*|x|)) := by gcongr
      _ = L*B^18*s*(H*|x|) := by ring
      _ ≤ (4*H)*(2*M) := mul_le_mul t.hi hx (by positivity) (by positivity)
      _ = _ := by ring
  rw [abs_div,abs_mul,hw,abs_mul,abs_of_pos (show 0 < M/(L*B^8) by positivity),
    ← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le b)
  calc
    _ = s*|x| *B^2 := by ring
    _ ≤ M/(L*B^8) := hh'
    _ ≤ M/(L*B^8)*(B*|y|) := le_mul_of_one_le_right (by positivity) hy
    _ = _ := by ring

theorem mixed_d (hh : 1 ≤ H) (hb : 8 ≤ B) (hl : 8 ≤ L) (hm : 1 ≤ M)
    (hε : 0 < ε) (he : B⁻¹ ≤ ε/2^24)
    (hx : H*|x| ≤ 2*V) (hr : M*V ≤ L*H) :
    |M/(L*B^8)*x| ≤ ε^2/(2048*1) := by
  have h := zero_lt_one.trans_le hh
  have b : 1 ≤ B := by linarith
  have e : 2*B^2 ≤ B^8 := by
    calc
      _ ≤ B*B^2 := by gcongr;linarith
      _ = B^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ b (by decide)
  rw [abs_mul,abs_of_pos (show 0 < M/(L*B^8) by positivity)]
  refine le_trans (b:=(B⁻¹)^2) ?_ ((pow_le_pow_left₀ (by positivity) he 2).trans ?_)
  · rw [inv_pow,← one_div,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    apply le_of_mul_le_mul_left _ h
    calc
      _ = M*(H*|x|)*B^2 := by ring
      _ ≤ M*(2*V)*B^2 := by gcongr
      _ = M*V*(2*B^2) := by ring
      _ ≤ L*H*B^8 := mul_le_mul hr e (by positivity) (by positivity)
      _ = _ := by ring
  · rw [div_pow]
    gcongr;norm_num

#print axioms mixed_side
#print axioms mixed_d
end PaperII.YChart

