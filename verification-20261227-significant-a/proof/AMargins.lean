import ATransport
import AMarginCore
import AChecks
import AGain
import ABlocks

/-! Unconditional determinant windows, including the free translations
for the parabolic and central mixed tests. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.AChart

theorem margins : ∃ k : Model → ℕ, ∀ c, Margin c (k c) :=
  all_margins exact_table

theorem mixed_window :
    ∃ k : ℕ, ∀ P : ℝ, 2 ≤ P → ∀ B : ℝ, 0 < B → ∀ h : Fin 4 → Gp,
      MixedClose (P^k)⁻¹ B h → expected .Me/2 ≤ |(minorMatrix .Me h).det| :=
  Me_margin exact_table

#print axioms margins
#print axioms mixed_window
end PaperII.AChart
