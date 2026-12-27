import APayment
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel diagonalState diagonal_deriv diagonalState_inverse_reverse)
namespace PaperII.AChart

variable {H B w U W : ℝ} {p : RefRates}

def large (H B : ℝ) (p : RefRates) := if p.U H * p.W H ≤ B^12*H then false else true

theorem bounded (hB : 8 ≤ B) (hH : 1 ≤ H) (hv : Valid B p) :
    p.U H ≤ B*H ∧ p.W H ≤ B*H := by
  have h : 1 ≤ B*H := one_le_mul_of_one_le_of_one_le (by linarith) hH
  rw [mul_comm] at h ⊢
  have b : 0 ≤ H := by linarith
  exact ⟨max_le h (mul_le_mul_of_nonneg_left hv.1 b),max_le h (mul_le_mul_of_nonneg_left hv.2.2.1 b)⟩

theorem parabolic_ready (hB : 8 ≤ B) (hH : 1 ≤ H) (hv : Valid B p)
    (hs : large H B p = false) (hw : |w| = H/B^24) :
    Ready .Pa p w B (H^66/B^2400) := by
  have b : 1 ≤ B := by linarith
  have b0 : 0 < B := by linarith
  have h : 0 < H := by linarith
  have he := hv.2.2.2
  have e : 0 < |p.e| := pos_of_mul_pos_right (zero_lt_one.trans_le he) b0.le
  have en := abs_pos.mp e
  have wn := abs_pos.mp (hw.symm ▸ (show 0 < H/B^24 by positivity) : 0 < |w|)
  have hW : 1 ≤ p.W H := le_max_left _ _
  have W0 := zero_lt_one.trans_le hW
  have hd : B * (p.W H * |p.d|) ≤ B^24 * |p.e| := by
    simp [large] at hs
    apply le_of_mul_le_mul_left _ (show 0 < B*H by positivity)
    calc
      _ = B^2 * (p.u H * p.W H) := by unfold RefRates.u; ring
      _ ≤ B^2 * (B^12*H) := by
        have hu : p.u H ≤ p.U H := le_max_right _ _
        exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hu W0.le).trans hs) (by positivity)
      _ = B^14*H := by ring
      _ ≤ B^24*H := by exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ b (by decide)) h.le
      _ ≤ B^24*H*(B*|p.e|) := le_mul_of_one_le_right (by positivity) he
      _ = _ := by ring
  have hx : w^2*p.e/2 ≠ 0 := by positivity
  have hy : w*p.e ≠ 0 := by positivity
  have hz : p.W H/B^24 ≠ 0 := by positivity
  refine ⟨_,_,_,hx,hy,hz,Or.inl ⟨rfl,?_,?_,?_,?_⟩,?_⟩
  · field_simp; ring
  · rw [show w*(p.W H/B^24)/(w*p.e)*p.d = p.W H*p.d/(B^24*p.e) by field_simp; ring,
        abs_div,abs_mul,abs_mul,abs_of_pos W0,abs_of_pos (show 0 < B^24 by positivity),
        ← one_div,div_le_div_iff₀ (by positivity) b0,one_mul,mul_comm _ B]
    exact hd
  · field_simp
  · rw [abs_mul,abs_div,hw,abs_of_pos (show 0 < p.W H /B^24 by positivity),
        div_div_div_cancel_right₀ (by positivity),div_mul_eq_mul_div,div_le_iff₀ W0,one_mul]
    exact le_max_right _ _
  · rw [factorPa hx hy hz]
    exact parab_gain hB h he hw

#print axioms bounded
#print axioms parabolic_ready
end PaperII.AChart

