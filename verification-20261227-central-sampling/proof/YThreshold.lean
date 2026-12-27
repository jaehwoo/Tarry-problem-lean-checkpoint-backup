import YSigned
import YSBridge

/-! Both signed threshold estimates use the same loss. -/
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

variable {B C θ a : ℝ}


open PaperII.AChart (Model AxisBounds)

variable {H W m X Y Z : ℝ} {c : Model}

theorem Signed.threshold (hs : Signed A j h x ψ δ B H W m a X Y Z)
    (hkind : Kind c a) {Δ : ℝ} (hΔ : Δ*2^42*(B^60)^190 ≤ c.gain H m 1 W) :
    Δ*2^42 ≤ |c.factor X Y Z| := by
  rcases hkind with ⟨rfl,h₀⟩|⟨rfl,h₁⟩
  · exact (hs.2.1 h₀).2 Δ hΔ
  exact (hs.2.2.1 h₁).2.2 Δ hΔ

theorem Signed.factor_bound (hs : Signed A j h x ψ δ B H W m a X Y Z)
    (hkind : Kind c a) (hB : 0 < B) :
    c.gain H m 1 W ≤ B^11400 * |c.factor X Y Z| := by
  have hp : 0 < (B^60)^190 := by positivity
  let d := c.gain H m 1 W / (B^60)^190 / 2^42
  have he : d*2^42 = c.gain H m 1 W / (B^60)^190 := div_mul_cancel₀ _ (by norm_num)
  have hd := hs.threshold hkind (Δ:=d) (by rw [he,div_mul_cancel₀ _ hp.ne'])
  rw [he,div_le_iff₀ hp,← pow_mul,mul_comm] at hd
  exact hd

#print axioms Signed.threshold
#print axioms Signed.factor_bound

end PaperII.YChart.Swap
