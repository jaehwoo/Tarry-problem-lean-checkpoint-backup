import YSComparison
import YSAssigned
import ACentralCriteria

/-! The comparison fractions fit inside the actual trace. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel rel_of_jet Span ScaledSlot)
open PaperII.FChart (firstRate)
namespace PaperII.YChart.Swap
variable {r e : ℕ} {K M U : ℝ} {b : Five 4} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 4} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}


theorem step_short {B a θ u H δ : ℝ} (ha : Branch B u a θ) (hB : 256 ≤ B)
    (hH : 0 < H) (hd : δ ≤ θ*H) :
    δ*4 ≤ H/2 := by
  have h1 : 1 ≤ B := by linarith
  have h9 : 8 ≤ B^9 := (by linarith : 8 ≤ B).trans (le_self_pow₀ h1 (by norm_num))
  have ht : θ ≤ 1/8 := (ha.step hB).2.trans (one_div_le_one_div_of_le (by norm_num) h9)
  linarith only [hd,mul_le_mul_of_nonneg_right ht hH.le]

#print axioms step_short
end PaperII.YChart.Swap

