import TCalibration
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (diagonalState RightMove common_left_minor moved_gram Rel)
namespace PaperII.FChart

variable {B H v r U u z : ℝ}

theorem pay {d j : ℕ} {A C : ℝ} (hB : 1 ≤ B) (hC : 0 ≤ C)
    (h : A ≤ B^d*C) (hj : d+j ≤ 20000) : A/B^20000 ≤ C/B^j := by
  have b := zero_lt_one.trans_le hB
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ B^d*C*B^j := mul_le_mul_of_nonneg_right h (by positivity)
    _ = C*B^(d+j) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hj) hC

theorem payM (hB : 1 ≤ B) (hH : 0 < H) (hr : H ≤ B*r) (hr0 : 0 < r) :
    H^55/B^20000 ≤ r^35*H^20/(B^5)^55 := by
  rw [← pow_mul]
  apply pay (d:=35) hB (by positivity) _ (by decide)
  calc
    H^55 = H^35*H^20 := by ring
    _ ≤ (B*r)^35*H^20 := by gcongr
    _ = _ := by ring

theorem payP (hB : 1 ≤ B) (hH : 0 < H) (hv : 0 ≤ v) (hz : v ≤ B^2*z) (hz0 : 0 < z) :
    H^35*v^31/B^20000 ≤ z^31*H^35/(B^18)^66 := by
  rw [← pow_mul]
  apply pay (d:=62) hB (by positivity) _ (by decide)
  calc
    _ ≤ H^35*(B^2*z)^31 := by gcongr
    _ = _ := by ring

theorem payShort (hB : 1 ≤ B) (hH : 0 < H) (hU : 0 < U)
    (hr : H ≤ B*r) (hu : U ≤ B*u) (hr0 : 0 < r) (hu0 : 0 < u) :
    H^54*U^14/B^20000 ≤ cubicPrice .C5 H (B^5) r u := by
  simp only [cubicPrice,if_true,← pow_mul]
  apply pay (d:=41) hB (by positivity) _ (by decide)
  calc
    H^54*U^14 = H^27*H^27*U^14 := by ring
    _ ≤ (B*r)^27*H^27*(B*u)^14 :=
      mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hH.le hr 27) (by positivity))
        (pow_le_pow_left₀ hU.le hu 14) (by positivity) (by positivity)
    _ = _ := by ring

theorem payTerminal (hB : 1 ≤ B) (hH : 0 < H) (hU : 0 < U) (hz : 0 < z)
    (hr : z ≤ B*r) (hu : U ≤ B*u) (hr0 : 0 < r) (hu0 : 0 < u) :
    H^6*z^29*U^35/B^20000 ≤ cubicPrice .C4 H (B^5) r u := by
  simp only [cubicPrice,reduceCtorEq,if_false,← pow_mul]
  apply pay (d:=64) hB (by positivity) _ (by decide)
  calc
    _ ≤ H^6*(B*r)^29*(B*u)^35 := by gcongr
    _ = _ := by ring

theorem payLong (hB : 1 ≤ B) (hH : 0 < H) (hU : 0 < U)
    (hr : H ≤ B*r) (hu : U ≤ B*u) (hr0 : 0 < r) (hu0 : 0 < u) :
    H^35*U^35/B^20000 ≤ cubicPrice .C4 H (B^5) r u := by
  rw [show H^35 = H^6*H^29 by ring]
  exact payTerminal hB hH hU hH hr hu hr0 hu0

#print axioms pay
#print axioms payM
#print axioms payP
#print axioms payShort
#print axioms payTerminal
#print axioms payLong
end PaperII.FChart

