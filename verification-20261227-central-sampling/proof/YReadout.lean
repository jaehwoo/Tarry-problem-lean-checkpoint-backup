import YRank
import YSIdentity
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel rel_of_jet Span ScaledSlot)
open PaperII.FChart (firstRate)
namespace PaperII.YChart.Swap

open PaperI.SamplingScaling PaperII.AChart
open scoped Classical

attribute [local irreducible] fullMinor
theorem readout : ∃ d : ℝ, 1 ≤ d ∧ ∀ (m : Model) {a B Δ : ℝ}
    (p : ℕ → Gp) (r : ℕ → ℝ) (r₀ : ℝ)
    (L : Fin m.m → Fin 3 → Fin 3 → ℝ) (b : Fin m.m → Fin 3 → ℝ),
    Kind m a → d ≤ B → (∀ i : Fin m.m, |r i.val| ≤ B) →
    L = (fun i => fullLinear r₀ (r i.val) (p i.val)) →
    b = (fun i => fullShift r₀ (p i.val)) →
    Δ*B^273 ≤ |(fullMinor m L b).det| →
    Minor 4 Δ (r:=3) (fun i => p i.val) := by
  obtain ⟨d,hd,h⟩ := transported
  refine ⟨d,hd,?_⟩
  intro m a B Δ p r r₀ L b ha hb hr hL hS hM
  have eq : swappedMinor m (fun i => p i.val) r₀ (fun i => r i.val) = fullMinor m L b := by
    rw [hL,hS]
    rfl
  have hx := @h m (fun i => p i.val) r₀ (fun i => r i.val) B Δ hb hr
  have he : Δ * B^273 ≤ |(swappedMinor m (fun i => p i.val) r₀ (fun i => r i.val)).det| := by
    rw [eq]
    exact hM
  specialize hx he
  rcases ha with ⟨rfl,_⟩|⟨rfl,_⟩ <;> exact hx

#print axioms readout
end PaperII.YChart.Swap
