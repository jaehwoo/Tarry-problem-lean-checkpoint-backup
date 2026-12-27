import SXVAllocatedTail
import QuarticLog

/-! II1285–1298. Transfer each restricted representative image to the
original affine frame, keeping the same coefficient subset. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
namespace PaperII.SRChart

theorem original_frame {P d H : ℝ} {decay : ℝ} {s : ℕ} {ℓ : Fin 3 → ℝ} {z : Gp}
    {c : PhysicalSpace} {B M : Matrix (Fin 3) (Fin 3) ℝ}
    (hP : 2 ≤ P) (hd : 0 < d) (hd' : d ≤ 1) (hH : 0 < H)
    (hf : IncFrame.Data ℓ c B z M) (U : Set (CoefficientSpace 6))
    (hv : coefficientMeasure 6 (FollowLabel.representative ℓ z '' U) ≤
      ENNReal.ofReal ((budget P d)^s * H^(-decay))) :
    coefficientMeasure 6 (affineCoefficientMap 6 c B '' U) ≤
      ENNReal.ofReal (P^(s+3*chi 6) * H^(-decay) *
        (1+Real.log P+Real.log d⁻¹)^(s+3*chi 6)) := by
  have hb := budget_ge hP hd hd'
  have hq : 2 ≤ budget P d := hP.trans hb
  have h8 : (8:ℝ) ≤ (budget P d)^3 :=
    (show (8:ℝ) ≤ 2^3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hq _)
  refine (DChart.restricted_anchor hf U).trans ?_
  refine (mul_le_mul_of_nonneg_left hv (zero_le _)).trans ?_
  have hq0 : 0 < budget P d := by linarith
  rw [← ENNReal.ofReal_mul (by positivity),← mul_assoc,mul_comm _ ((budget P d)^s)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (budget P d)^(s+3*chi 6) * H^(-decay) := by
      rw [pow_add,pow_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h8 _) (by positivity))
        (by positivity)
    _ = _ := by unfold budget lg; rw [mul_pow,mul_right_comm]

#print axioms original_frame
end PaperII.SRChart

