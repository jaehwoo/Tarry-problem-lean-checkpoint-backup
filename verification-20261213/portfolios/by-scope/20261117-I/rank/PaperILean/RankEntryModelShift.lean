import PaperILean.OriginalPureXProfile
import PaperILean.OriginalGaussFixedFrameArea

/-! The actual normal translation and two shears preserve the exact rank-four
model family I701. The transformed invariant uses the literal two branches. -/

namespace PaperI.RankEntryModelShift

def normalFrame (u a b : ℝ) : Fin 6 → ℝ := ![a, b, u, 0, 0, 0]

theorem model_invariant_shift (r s t v w γ u a b : ℝ) (x : Fin 3 → ℝ) :
    originalClassifiedInvariant r s t v w γ (originalUpperAffineEval (normalFrame u a b) x) =
      originalClassifiedInvariant r s (t-a) (v-a*γ) (w-b) γ x + u := by
  simp [originalClassifiedInvariant, originalUpperAffineEval, normalFrame]
  ring

theorem model_pivot_shift {r s v γ a : ℝ} (hrγ : r*γ = 0) :
    r*(v-a*γ)-s*s = r*v-s*s := by
  calc
    r*(v-a*γ)-s*s = r*v-s*s-a*(r*γ) := by ring
    _ = r*v-s*s := by rw [hrγ, mul_zero, sub_zero]

theorem original_model_after_normalization
    (F : (Fin 3 → ℝ) → ℝ) (f : ℝ → ℝ) (r s t v w γ l m K u a b : ℝ)
    (hF : ∀ x, F x = f (originalClassifiedInvariant r s t v w γ x) +
      l*(x 1 - γ/2*(x 2)^2) + m*x 2 + K)
    (hrγ : r*γ=0) (hΔ : r*v-s*s ≠ 0) :
    r*γ=0 ∧ r*(v-a*γ)-s*s ≠ 0 ∧ ∀ x,
      F (originalUpperAffineEval (normalFrame u a b) x) =
        f (originalClassifiedInvariant r s (t-a) (v-a*γ) (w-b) γ x + u) +
        l*(x 1 - γ/2*(x 2)^2) + m*x 2 + K := by
  refine ⟨hrγ, ?_, ?_⟩
  · rw [model_pivot_shift hrγ]
    exact hΔ
  · intro x
    rw [hF, model_invariant_shift]
    simp [originalUpperAffineEval, normalFrame]

end PaperI.RankEntryModelShift
