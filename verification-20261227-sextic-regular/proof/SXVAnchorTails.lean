import SXVLevels
import SXVNetApplication
import DNetAnchor

/-! II1285–1301 and II1407. Use the RQ comparison on the same subcollection.
The representative map contributes at most 8 to each determinant
factor, hence a budget exponent of three times the character. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection
open scoped Classical
namespace PaperII.SVChart

variable {κ ρ : Type} {r N : ℕ} {K M W D : ℝ} {F : ∀ z : Five 6, Family z K M r N W}

theorem assigned_tails {c : κ → PhysicalSpace} {B H : κ → Matrix (Fin 3) (Fin 3) ℝ}
    {Q : ℝ} {s t : ℕ}
    (A : Universal F D) (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (S : Set (CoefficientSpace 6)) (sub : CoefficientSpace 6 → κ → Prop)
    (hf : ∀ j, IncFrame.Data (ℓ (q j)) (c j) (B j) (g j) (H j))
    (hQ : 2 ≤ Q) (ht : s + 3*chi 6 ≤ t)
    (hvol : ∀ j n, 0 < n → coefficientMeasure 6 (rqPart A q ℓ g S sub j n) ≤
      ENNReal.ofReal (Q^s * ((2:ℝ)^n)^(-(148:ℝ)))) :
    Tails c B sub S (assigned A q ℓ g) (fun i => level i.2) Q t := by
  intro j n hn
  refine (DChart.restricted_anchor (hf j) (phasePart A q ℓ g S sub j n)).trans ?_
  refine (mul_le_mul_of_nonneg_left (hvol j n hn) (zero_le _)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity),← mul_assoc,mul_comm _ (Q^s)]
  apply ENNReal.ofReal_le_ofReal
  have hQ1 : 1 ≤ Q := by linarith
  have h8 : (8:ℝ) ≤ Q^3 :=
    (show (8:ℝ) ≤ 2^3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hQ 3)
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (pow_le_pow_right₀ hQ1 ht)) (by positivity)
  rw [pow_add,pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h8 _) (by positivity)

#print axioms assigned_tails
end PaperII.SVChart
