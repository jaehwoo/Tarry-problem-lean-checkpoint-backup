import HLMarginCore
import HLHeight

/-! Unconditional determinant windows, including the free translations
for the parabolic and central mixed tests. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.LRChart

theorem complete (m : Model) : Finite11.CompleteMinor m.idx :=
  Finite11.complete_minor _ (model_ok _)

#print axioms complete

theorem exact_table : CorrectTable :=
  fun m => ⟨exact_expected m, Finite11.half_loss m.idx (model_ok m)⟩
#print axioms exact_table

theorem margins : ∃ k : Model → ℕ, ∀ c, Margin c (k c) :=
  all_margins exact_table

theorem mixed_window :
    ∃ k : ℕ, ∀ P : ℝ, 2 ≤ P → ∀ B : ℝ, 0 < B → ∀ h : Fin 4 → Gp,
      MixedClose (P^k)⁻¹ B h → expected .Me/2 ≤ |(minorMatrix .Me h).det| :=
  Me_margin exact_table

#print axioms margins
#print axioms mixed_window
end PaperII.LRChart
end
