import PaperILean.Nov17VerticalOrdinaryNativeProducts
import PaperILean.CollarExponentMargins

noncomputable section
namespace PaperI.CollarVolume

open CollarExponentMargins
open scoped ENNReal

open private PaperI.CollarExponentMargins.U_eq from PaperILean.CollarExponentMargins in
/-- Identify the exponent in I2659 with the saved arithmetic, including the endpoint margin. -/
theorem collar_beta_formula_margin {k m : ℕ} (hk : 9 ≤ k) (hm : 2 ≤ m) (hmk : 2*m ≤ k) :
    beta k m = SurfaceExponentMargins.scalarH (degree k m) + chiR k - chiR (degree k m) -
      6*(k : ℝ)-2 ∧ chiR k+4 ≤ beta k m := by
  have hD : degree k m ≤ k := by unfold degree SurfaceExponentMargins.degree; omega
  refine ⟨?_, (collar_exponent_margins_stage.2.2.2.2.2 k m hk hm hmk).2.2.2.2.2⟩
  unfold beta
  rw [PaperI.CollarExponentMargins.U_eq k m hD]

/-- Combine the five bounds in the precise order of the H₃ incidence inequality.
All geometric quantities are extended nonnegative reals. The physical area denominator
stays paired with the volume of the fixed-frame endpoint window. -/
theorem collar_volume_powers {k m : ℕ} (hk : 9 ≤ k) (hm : 2 ≤ m) (hmk : 2*m ≤ k)
    {P L : ℝ} (hP : 1 ≤ P) (hL : 1 ≤ L)
    (s j i f p h : ℕ) {E N J I F V H a : ℝ≥0∞}
    (hinc : E ≤ N * ((J * (I * F * V * H)) / a))
    (hnet : N ≤ ENNReal.ofReal (P^s * L^(5*k-1)))
    (hjac : J ≤ ENNReal.ofReal (P^j))
    (hshear : I ≤ ENNReal.ofReal (P^i * L))
    (hfree : F ≤ ENNReal.ofReal (P^f * L^(-WideRibbon.scalarIndexSum k m + (k : ℝ))))
    (harea : V / a ≤ ENNReal.ofReal (P^p * L^2))
    (hhaar : H ≤ ENNReal.ofReal (P^h)) :
    E ≤ ENNReal.ofReal (P^(s+j+i+f+p+h) * L^(-beta k m)) ∧
      chiR k+4 ≤ beta k m := by
  have hLpos : 0 < L := by linarith
  have hPpos : 0 < P := by linarith
  have hcast : ((5*k-1 : ℕ) : ℝ) = 5*(k:ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 5*k)]
    push_cast
    ring
  have hl :
      L^(5*k-1) * L * L^(-WideRibbon.scalarIndexSum k m + (k:ℝ)) * L^2 =
      L^(-beta k m) := by
    calc
      _ = L^((5*k-1:ℕ):ℝ) * L^(1:ℝ) * L^(-WideRibbon.scalarIndexSum k m + (k:ℝ)) * L^(2:ℝ) := by
        norm_num
      _ = _ := by
        rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
        congr 1
        rw [hcast,VerticalRibbon.scalarIndexSum_eq_surface_U hm (by omega)]
        unfold beta U
        ring
  refine ⟨hinc.trans ?_, (collar_beta_formula_margin hk hm hmk).2⟩
  calc
    _ = N * J * I * F * (V/a) * H := by
      simp only [ENNReal.div_eq_inv_mul]
      ac_rfl
    _ ≤ ENNReal.ofReal (P^s * L^(5*k-1)) * ENNReal.ofReal (P^j) *
        ENNReal.ofReal (P^i * L) * ENNReal.ofReal (P^f * L^(-WideRibbon.scalarIndexSum k m + (k:ℝ))) *
        ENNReal.ofReal (P^p * L^2) * ENNReal.ofReal (P^h) :=
      mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' hnet hjac) hshear) hfree) harea) hhaar
    _ = ENNReal.ofReal ((P^s * L^(5*k-1)) * P^j * (P^i * L) *
        (P^f * L^(-WideRibbon.scalarIndexSum k m + (k:ℝ))) * (P^p * L^2) * P^h) := by
      simp (disch := positivity) only [ENNReal.ofReal_mul]
    _ = _ := by
      apply congrArg ENNReal.ofReal
      rw [← hl]
      simp only [pow_add]
      ring

end PaperI.CollarVolume
