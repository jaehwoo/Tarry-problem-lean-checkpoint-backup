import PaperILean.RankEntryModelShift
import PaperILean.OriginalModelBoxTheorem

/-! Complete original coefficient comparison when the actual phase and exact
model are centered using their own normal roots and their own two shears. -/

namespace PaperI.RankEntryCenteredComparison

open RankEntryModelShift

private theorem complete_norm_add {k : ℕ} (F G : CoefficientSpace k) :
    coefficientEuclideanNorm (F+G) ≤ coefficientEuclideanNorm F + coefficientEuclideanNorm G := by
  simp only [coefficientEuclideanNorm_eq_norm, map_add]
  exact norm_add_le _ _

theorem normalFrame_add (u a b u₀ a₀ b₀ : ℝ) :
    originalUpperAffineComp (normalFrame u₀ a₀ b₀) (normalFrame (u-u₀) (a-a₀) (b-b₀)) =
      normalFrame u a b := by
  ext i
  fin_cases i <;> simp [normalFrame, originalUpperAffineComp]

theorem separately_centered_coefficient_comparison (k : ℕ) :
    ∃ C₁ C₂ : ℝ, 1 ≤ C₁ ∧ 1 ≤ C₂ ∧
      ∀ (F G : CoefficientSpace k) (T : ℝ), 0 ≤ T →
      ∀ (u a b u₀ a₀ b₀ : ℝ),
      let f := normalFrame u a b
      let g := normalFrame u₀ a₀ b₀
      let h := normalFrame (u-u₀) (a-a₀) (b-b₀)
      ‖f‖ ≤ T → ‖g‖ ≤ T → ‖h‖ ≤ 1 →
      coefficientEuclideanNorm (originalUpperCoefficientPullback F f - originalUpperCoefficientPullback G g) ≤
        C₁*(3*(1+T))^(2*k) * (coefficientEuclideanNorm (F-G) + C₂*‖h‖*coefficientEuclideanNorm G) := by
  obtain ⟨C₁,hC₁,hpoly⟩ := originalUpperCoefficient_polynomial_bound k
  obtain ⟨C₂,hC₂,hnear⟩ := originalUpperCoefficientPullback_near_identity k
  refine ⟨C₁,C₂,hC₁,hC₂,?_⟩
  intro F G T hT u a b u₀ a₀ b₀
  dsimp only
  let f := normalFrame u a b
  let g := normalFrame u₀ a₀ b₀
  let h := normalFrame (u-u₀) (a-a₀) (b-b₀)
  intro hf hg hh
  have hcomp : originalUpperCoefficientPullback G f =
      originalUpperCoefficientPullback (originalUpperCoefficientPullback G g) h := by
    rw [originalUpperCoefficientPullback_comp, normalFrame_add]
  have hsub : originalUpperCoefficientPullback F f - originalUpperCoefficientPullback G f =
      originalUpperCoefficientPullback (F-G) f := by
    symm
    exact map_sub (affineCoefficientMap k ![f 2,f 4,f 5] (originalUpperLinearMatrix f)) F G
  have hsum : originalUpperCoefficientPullback F f - originalUpperCoefficientPullback G g =
      originalUpperCoefficientPullback (F-G) f +
       (originalUpperCoefficientPullback (originalUpperCoefficientPullback G g) h -
        originalUpperCoefficientPullback G g) := by rw [← hsub, ← hcomp]; abel
  change coefficientEuclideanNorm (originalUpperCoefficientPullback F f - originalUpperCoefficientPullback G g) ≤ _
  rw [hsum]
  calc
    _ ≤ coefficientEuclideanNorm (originalUpperCoefficientPullback (F-G) f) +
          coefficientEuclideanNorm (originalUpperCoefficientPullback (originalUpperCoefficientPullback G g) h -
            originalUpperCoefficientPullback G g) := complete_norm_add _ _
    _ ≤ (C₁*(3*(1+T))^(2*k))*coefficientEuclideanNorm (F-G) +
          C₂*‖h‖*((C₁*(3*(1+T))^(2*k))*coefficientEuclideanNorm G) := by
      apply add_le_add (hpoly T hT (F-G) f hf)
      refine (hnear (originalUpperCoefficientPullback G g) h hh).trans ?_
      exact mul_le_mul_of_nonneg_left (hpoly T hT G g hg) (by positivity)
    _ = _ := by ring

end PaperI.RankEntryCenteredComparison
