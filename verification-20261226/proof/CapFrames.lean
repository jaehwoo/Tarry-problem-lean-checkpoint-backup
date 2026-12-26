import CapScale
import ThinSourceNormalizer

/-! I917 and I924. A relative homogeneous norm cancels the common
left factor. No absolute coordinate of the physical anchor enters the bound. -/
noncomputable section
namespace PaperI.Incidence
open ThinSource OriginalNets
open scoped Matrix Matrix.L2OpNorm

theorem cap_frame_power {L : ℕ} {P : ℝ} (hP : 2 ≤ P) :
    originalModelBoxFrameBound (P^L) (1+P^5) ≤ P^(2*L+38) := by
  have h1 := one_le_two.trans hP
  have h0 := zero_lt_one.trans_le h1
  have h5 := one_le_pow₀ h1 (n:=5)
  have h6 : 41 ≤ P^6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hP 6)
  have h11 : 1+20*(1+P^5) ≤ P^11 := by
    rw [show (11:ℕ) = 6+5 from rfl,pow_add]
    linarith only [h5,mul_le_mul_of_nonneg_right h6 (pow_nonneg h0.le 5)]
  let Y := 2*L+33
  have hsize : (P^L)^2 * (1+20*(1+P^5))^3 ≤ P^Y := by
    rw [show Y = L*2+11*3 by unfold Y; omega,pow_add,pow_mul,pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h11 _) (by positivity)
  have hc : 31 ≤ P^5 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hP _)
  unfold originalModelBoxFrameBound originalModelBoxSize
  rw [show 2*L+38=5+Y by unfold Y; omega,pow_add P 5 Y]
  linarith only [hsize, one_le_pow₀ h1 (n:=Y), mul_le_mul_of_nonneg_right hc (pow_nonneg h0.le Y)]

theorem cap_cancel (g u v : Gp) :
    originalUpperRelativeFrame (originalUpperAffineComp g u) (originalUpperAffineComp g v)
      = originalUpperRelativeFrame u v := by
  have he (r : Gp) : originalUpperRelativeFrame g (originalUpperAffineComp g r) = r := by
    unfold originalUpperRelativeFrame
    rw [← originalUpperAffineComp_assoc,(originalUpperAffineComp_inv g).1]
    ext i
    fin_cases i <;> simp [originalUpperAffineComp]
  rw [← originalUpperRelativeFrame_comp _ g _,originalUpperRelativeFrame_reverse g,he,he]
  rfl

theorem cap_relative {P : ℝ} {L : ℕ} {u v : Gp} (g : Gp) (hp : 2 ≤ P)
    (hu : ‖u‖ ≤ originalModelBoxFrameBound (P^L) (1+P^5))
    (hv : ‖v‖ ≤ originalModelBoxFrameBound (P^L) (1+P^5)) :
    ‖originalAffineHomogeneousMatrix
      (originalUpperRelativeFrame (originalUpperAffineComp g u) (originalUpperAffineComp g v))‖
      ≤ P^(capPower L) := by
  rw [cap_cancel,← originalAffineHomogeneousMatrix_relative,capPower,pow_add]
  exact (norm_mul_le _ _).trans (mul_le_mul
    (homogeneous_power hp (hu.trans (cap_frame_power hp))).2
    (homogeneous_power hp (hv.trans (cap_frame_power hp))).1
    (norm_nonneg _) (pow_nonneg (zero_le_one.trans (one_le_two.trans hp)) _))

#print axioms cap_relative
end PaperI.Incidence
