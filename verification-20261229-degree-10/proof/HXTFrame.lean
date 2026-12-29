import HXFSlot
import TFrame
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (RefRates Portion)
namespace PaperII.XFChart
def PathInput (H K B : ℝ) (p : RefRates) (σ : ℝ) (J : CoefficientSpace 10) : Prop :=
  ∃ f : ℝ → Gp, FTrace K H J σ f ∧
    ∀ s : ℝ, 0 < s → s*4 ≤ H/2 → 8*s*B^2 ≤ B⁻¹*H →
      Portion p f s (σ*s) B B⁻¹

end PaperII.XFChart
