import ARescale
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel diagonalState diagonal_deriv diagonalState_inverse_reverse)
namespace PaperII.AChart

variable {H B w U W : ℝ} {p : RefRates}
theorem parab_gain (hB : 8 ≤ B) (hH : 0 < H) (he : 1 ≤ B*|p.e|)
    (hw : |w| = H/B^24) :
    H^66/B^2400 * 2^42 ≤ |w^2*p.e/2|^31 * |w*p.e|^4 := by
  have b : 1 ≤ B := by linarith
  have hbp := zero_lt_one.trans_le b
  have hp : (2:ℝ)^73*(B^24)^66*B^35 ≤ B^2400 := by
    calc
      _ ≤ B^73*(B^24)^66*B^35 := by gcongr; linarith
      _ = B^1692 := by ring
      _ ≤ _ := pow_le_pow_right₀ b (by decide)
  rw [abs_div,abs_mul,abs_mul,abs_pow,hw,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  let R := ((H/B^24)^2*|p.e|/2)^31*(H/B^24*|p.e|)^4
  change _ ≤ R
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ ≤ H^66*2^42*(B*|p.e|)^35 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ he)
    _ = R*(2^73*(B^24)^66*B^35) := by
      unfold R
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by unfold R; positivity)

theorem cubic_gain (hB : 8 ≤ B) (hH : 0 < H) (hU : 1 ≤ U) (hW : 1 ≤ W)
    (hu : U ≤ 2*p.u H) (hv : W ≤ 2*p.w H)
    (hw : |w| = H/B^5) :
    H^29*U^43*W^27/B^2400 * 2^42 ≤
      |w^3*p.d*p.f|^29*|w^2*p.d*p.f|^14/|w*p.f|^16 := by
  have b : 1 ≤ B := by linarith
  have hbp := zero_lt_one.trans_le b
  have hf : 0 < |p.f| := pos_of_mul_pos_right
    (show 0 < H*|p.f| by unfold RefRates.w at hv;linarith only [hv,hW]) hH.le
  have hp : (2:ℝ)^112*(B^5)^99 ≤ B^2400 := by
    calc
      _ ≤ B^112*(B^5)^99 := by gcongr;linarith
      _ = B^607 := by ring
      _ ≤ _ := pow_le_pow_right₀ b (by decide)
  simp only [abs_mul,abs_pow,hw]
  let R := ((H/B^5)^3*|p.d| * |p.f|)^29*((H/B^5)^2*|p.d| * |p.f|)^14/(H/B^5*|p.f|)^16
  change _ ≤ R
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ ≤ H^29*(2*p.u H)^43*(2*p.w H)^27*2^42 := by gcongr; unfold RefRates.u; positivity
    _ = R*(2^112*(B^5)^99) := by unfold R RefRates.u RefRates.w;field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by unfold R; positivity)
#print axioms parab_gain
#print axioms cubic_gain
end PaperII.AChart

