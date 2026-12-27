import YActualSamples
import YPowerChoice
import YSChart
import YTenActual

/-! II1030–1054. Choose the comparison powers after the ordinary
threshold. The last product cutoff can now include all conditioning. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperI.ChartSelection PaperI.FittedRateErrorStage
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open PaperII.FChart (chartPart)
open scoped Classical
namespace PaperII.YChart.Swap
open PaperII.Quartic (budget_ge)
open Actual (Remainder direct_bound)


theorem interchange (n f e : ℕ) (hn : 3 ≤ n) :
    ∃ l ≥ n*60, ∃ s : ℕ, ∀ {P H d U : ℝ} {r g : ℕ} {D : Five 4 → ℝ}
      {Y : Set (CoefficientSpace 4)}, 2 ≤ P → 1 ≤ H → 0 < d → d ≤ 1 →
      H ≤ P^e/d → 0 ≤ U → ComparisonBound 4 r (P^f) U D (P^g) → 5*g ≤ n →
      (∀ C B ε : ℝ, Powers (P^f) U (P^n) C B (P^l) ε →
        ∀ J ∈ Y, MeshData J H (P^f) (P^n) C B ε) →
      coefficientMeasure 4 Y ≤ ENNReal.ofReal ((Quartic.budget P d)^s * H^(-(36:ℝ))) := by
  obtain ⟨k,b₀,hk⟩ := actual_samples
  obtain ⟨c,b,hb,h⟩ := power_choice n k b₀ hn
  let l := 12*b + 60*n
  obtain ⟨β,hβ⟩ := hk b hb
  obtain ⟨s,hs⟩ := physical_budget f β b (b*12000) e
  refine ⟨l,by unfold l;omega,s,?_⟩
  intro P H d U r g D Y hP hH hd hd' he hU hc hg hm
  have hp : 1 ≤ P := by linarith
  have hw := h l le_rfl P hP (one_le_pow₀ hp) hU hc hg
  have h10 : (P^n)^10 ≤ (P^b)^100 :=
    ((pow_le_pow_right₀ (one_le_pow₀ hp) (by decide : 10 ≤ 100)).trans hw.nb).trans
      (le_self_pow₀ (one_le_pow₀ hp) (by decide))
  exact hs (commonLevels (P^b) H (P^n)) Y hP (by positivity : 0 ≤ P^f)
    (by rw [Real.rpow_natCast]) hw.b8 le_rfl (by positivity) (pow_mul P b 12000).symm.le
    (by positivity) h10 hd hd' he hH (fun J hJ => hβ hP hH hw.b8 hw.cb (hm _ _ _ hw J hJ))

#print axioms interchange
end PaperII.YChart.Swap

