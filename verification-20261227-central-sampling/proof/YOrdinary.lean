import AComplete
import YGrouped

noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperI.ChartSelection
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic PaperII.DChart
open PaperII.FChart (chartPart short_event envelope residualBin)
open scoped Classical
namespace PaperII.YChart

abbrev SwapRule := Set (CoefficientSpace 4) → ℝ → ℝ → ℝ → ℝ → Set (CoefficientSpace 4)

def OrdinaryLong (T : Parameters 4) (r a b v e₀ : ℕ) (SwapPart : SwapRule) : Prop :=
  ∃ s d n l : ℕ, ∀ {κ ρ : Type} {P δ τ β δ₁ : ℝ} {m : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}
    (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (S : Set (CoefficientSpace 4)) (sub : CoefficientSpace 4 → κ → Prop) (j : κ) (e : ℕ),
    2 ≤ P → Result T (jointAgenda 4) r m a b v 24 τ β P δ F A → P^d ≤ (2:ℝ)^e →
      0 < δ₁ → δ₁ ≤ 1 → (2:ℝ)^e ≤ P^e₀/δ₁ →
      let Y := chartPart A q ℓ g S sub j e .Ty
      coefficientMeasure 4 Y ≤
        ENNReal.ofReal ((budget P δ₁)^s * ((2:ℝ)^e)^(-(36:ℝ))) +
        coefficientMeasure 4 (SwapPart Y ((2:ℝ)^e) (P^T.grid) (P^n) (P^l))

end PaperII.YChart

