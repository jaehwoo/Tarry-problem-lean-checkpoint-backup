import TBounds
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (diagonalState RightMove common_left_minor moved_gram Rel)
namespace PaperII.FChart

variable {H B L w : ℝ} {p : RefRates}
theorem nonzero_clock (hH : 0 < H) (hL : 0 < L) (hw : |w| = H/L) : w ≠ 0 :=
  abs_pos.mp ((div_pos hH hL).trans_eq hw.symm)
theorem calibrateM (hH : 0 < H) (hL : 0 < L) (hw : |w| = H/L)
    (ha : 0 < p.r H) :
    ReadyTest .M5 p w B ((p.r H)^35 * H^20/L^55) := by
  have hz := nonzero_clock hH hL hw
  have hα : p.a ≠ 0 := abs_pos.mp (pos_of_mul_pos_right ha hH.le)
  refine ⟨w*p.a,1,mul_ne_zero hz hα,one_ne_zero,hz,?_,?_⟩
  · change w*1/(w*p.a)*p.a = 1
    field_simp
  · rw [factorM hz,abs_mul,hw,RefRates.r]
    exact le_of_eq (by ring)
theorem calibrateP (hH : 0 < H) (hL : 0 < L) (hw : |w| = H/L)
    (hB : 0 < B) (hc : 0 < p.v H)
    (hs : B*|p.a| * p.U H ≤ L*p.v H) :
    ReadyTest .P4 p w B ((p.v H)^31 * H^35/L^66) := by
  have hz := nonzero_clock hH hL hw
  have hχ : p.c ≠ 0 := abs_pos.mp (pos_of_mul_pos_right hc hH.le)
  have hU : 0 < p.U H := zero_lt_one.trans_le (le_max_left _ _)
  have hx := mul_ne_zero (pow_ne_zero 2 hz) hχ
  have hy : p.U H / L^2 ≠ 0 := by positivity
  refine ⟨w^2*p.c,p.U H/L^2,hx,hy,hz,?_,?_⟩
  · refine ⟨?_,?_,?_⟩
    · rw [abs_mul,abs_div,abs_mul,abs_mul,abs_pow,abs_of_pos (div_pos hU (pow_pos hL 2)),hw]
      have ho : 0 < |p.c| := abs_pos.mpr hχ
      unfold RefRates.v at hs
      field_simp
      rw [div_le_div_iff₀ (by positivity) hB]
      nlinarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ H*L^2 by positivity)]
    · field_simp
    · rw [abs_mul,abs_div,abs_pow,hw,abs_of_pos (div_pos hU (pow_pos hL 2))]
      have hm : H^2*|p.d| ≤ p.U H := le_max_right _ _
      field_simp
      exact (div_le_one hU).mpr hm
  · rw [factorP hx hy hz,abs_mul,abs_pow,hw,RefRates.v]
    exact le_of_eq (by ring)
def cubicPrice (c : Model) (H L r u : ℝ) :=
  if c = .C5 then r^27*H^27*u^14/L^82 else r^29*H^6*u^35/L^105
theorem calibrateC (c : Model) (hc : c = .C5 ∨ c = .C4) (hH : 0 < H)
    (hL : 0 < L) (hw : |w| = H/L) (hB : 0 < B) (ha : 0 < p.r H) (hd : 0 < p.u H)
    (hs : B*L*H*p.v H ≤ p.r H*p.u H) :
    ReadyTest c p w B (cubicPrice c H L (p.r H) (p.u H)) := by
  have hz := nonzero_clock hH hL hw
  have hα : p.a ≠ 0 := abs_pos.mp (pos_of_mul_pos_right ha hH.le)
  have hδ : p.d ≠ 0 := abs_pos.mp (pos_of_mul_pos_right hd (sq_nonneg H))
  have hx : w^3*p.a*p.d ≠ 0 := by positivity
  have hy : w^2*p.d ≠ 0 := by positivity
  refine ⟨w^3*p.a*p.d,w^2*p.d,hx,hy,hz,?_,?_⟩
  · have h1 : w*(w^2*p.d)/(w^3*p.a*p.d)*p.a = 1 := by field_simp; ring
    have h2 : |w^2/(w^3*p.a*p.d)*p.c| ≤ B⁻¹ := by
      rw [abs_mul,abs_div,abs_mul,abs_mul,abs_pow,abs_pow,hw]
      have ho := abs_pos.mpr hα
      have ho' := abs_pos.mpr hδ
      unfold RefRates.v RefRates.r RefRates.u at hs
      rw [show B*L*H*(H*|p.c|) = H^2*(B*L*|p.c|) by ring,
        show H*|p.a| * (H^2*|p.d|) = H^2*(H*|p.a| * |p.d|) by ring] at hs
      have hh := le_of_mul_le_mul_left hs (pow_pos hH 2)
      field_simp
      rw [div_le_div_iff₀ (by positivity) hB]
      nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ H^2*L^2 by positivity)]
    have h3 : w^2/(w^2*p.d)*p.d = 1 := by field_simp
    rcases hc with rfl|rfl <;> exact ⟨h1,h2,h3⟩
  · rcases hc with rfl|rfl
    · rw [factorC5 hx hy hz]
      simp only [abs_mul,abs_pow,hw,RefRates.u,RefRates.r,cubicPrice,if_true]
      have ho := abs_pos.mpr hδ
      apply le_of_eq
      field_simp
      ring
    · rw [factorC4 hx hy hz]
      simp only [abs_mul,abs_pow,hw,RefRates.u,RefRates.r,cubicPrice,reduceCtorEq,if_false]
      exact le_of_eq (by ring)
#print axioms nonzero_clock
#print axioms calibrateM
#print axioms calibrateP
#print axioms calibrateC
end PaperII.FChart

