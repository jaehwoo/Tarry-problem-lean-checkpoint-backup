import AParabolicReady
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel diagonalState diagonal_deriv diagonalState_inverse_reverse)
namespace PaperII.AChart

variable {H B w U W : ℝ} {p : RefRates}

theorem cubic_ready (hB : 8 ≤ B) (hH : 1 ≤ H) (hv : Valid B p)
    (hs : large H B p = true) (hw : |w| = H/B^5)
    (hU : 1 ≤ U) (hW : 1 ≤ W) (hu : U ≤ 2*p.U H) (hv' : W ≤ 2*p.W H) :
    Ready .Ce p w B (H^29*U^43*W^27/B^2400) := by
  have b : 1 ≤ B := by linarith
  have b0 : 0 < B := by linarith
  have h : 0 < H := by linarith
  have wn := abs_pos.mp (hw.symm ▸ (show 0 < H/B^5 by positivity) : 0 < |w|)
  obtain ⟨h1,h2⟩ := bounded hB hH hv
  simp [large] at hs
  have hle : B*H ≤ B^12*H := mul_le_mul_of_nonneg_right (le_self_pow₀ b (by decide)) h.le
  have a : 1 ≤ p.u H := by
    by_contra! q
    rw [RefRates.U,max_eq_left q.le,one_mul] at hs
    exact (not_le_of_gt hs) (h2.trans hle)
  have c : 1 ≤ p.w H := by
    by_contra! q
    rw [RefRates.W,max_eq_left q.le,mul_one] at hs
    exact (not_le_of_gt hs) (h1.trans hle)
  rw [RefRates.U,max_eq_right a] at hs hu
  rw [RefRates.W,max_eq_right c] at hs hv'
  have d := pos_of_mul_pos_right (zero_lt_one.trans_le a : 0 < H*|p.d|) h.le
  have f := pos_of_mul_pos_right (zero_lt_one.trans_le c : 0 < H*|p.f|) h.le
  have dn := abs_pos.mp d
  have fn := abs_pos.mp f
  have he : |p.e| *B*(B^5) ≤ H*|p.d| * |p.f| := by
    apply le_of_mul_le_mul_right _ h
    calc
      _ ≤ B*B*B^5*H := by have he' := hv.2.1;gcongr
      _ = B^7*H := by ring
      _ ≤ B^12*H := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ b (by decide)) h.le
      _ ≤ p.u H*p.w H := hs.le
      _ = _ := by unfold RefRates.u RefRates.w; ring
  have hx : w^3*p.d*p.f ≠ 0 := by positivity
  have hy : w^2*p.d*p.f ≠ 0 := by positivity
  have hz : w*p.f ≠ 0 := by positivity
  refine ⟨_,_,_,hx,hy,hz,Or.inr ⟨rfl,?_,?_,?_,?_⟩,?_⟩
  · field_simp; ring
  · field_simp; ring
  · rw [show w/(w^2*p.d*p.f)*p.e = p.e/(w*p.d*p.f) by field_simp; ring,
        abs_div,abs_mul,abs_mul,hw,← one_div,div_le_div_iff₀ (by positivity) b0,one_mul,
        div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact he
  · field_simp
  · rw [factorCe hx hy hz]
    exact cubic_gain hB h hU hW hu hv' hw

#print axioms cubic_ready
end PaperII.AChart

