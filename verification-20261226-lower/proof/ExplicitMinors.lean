import D4Stability
import CMf
import CPf
import CCf5
import CCf4
import CPa
import CMe
import CLe
import CCe
import CMd
import CCd

/-! The ten exact certificates concern the literal coefficient minors of S835-S853. -/
namespace PaperI.PortfolioSlopes

theorem abs_minorMatrix_model (m : Model) :
    |(minorMatrix m (modelStates m)).det| = expected m := by
  cases m
  · exact PaperI.IntegerRows.BMf.actual_abs_det
  · exact PaperI.IntegerRows.BPf.actual_abs_det
  · exact PaperI.IntegerRows.BCf5.actual_abs_det
  · exact PaperI.IntegerRows.BCf4.actual_abs_det
  · exact PaperI.IntegerRows.BPa.actual_abs_det
  · exact PaperI.IntegerRows.BMe.actual_abs_det
  · exact PaperI.IntegerRows.BLe.actual_abs_det
  · exact PaperI.IntegerRows.BCe.actual_abs_det
  · exact PaperI.IntegerRows.BMd.actual_abs_det
  · exact PaperI.IntegerRows.BCd.actual_abs_det

theorem monomialIndex_card : Fintype.card (MonomialIndex 4) = 34 := by
  simpa using (Fintype.card_congr inputEquiv).symm

end PaperI.PortfolioSlopes


/-! Whole Supplement lemma low:4:rr:minor_lemma (S835-S853).
The matrix uses the original coefficient action and the literal selected rows.
The inverse-power windows apply only to each model's significant core rates. -/
open scoped BigOperators
namespace PaperI.PortfolioSlopes
open PortfolioMinorStability

theorem explicit_minor_lemma :
    Fintype.card (MonomialIndex 4) = 34 ∧
    (∀ m : Model, Function.Injective (literalRows m) ∧
      |(minorMatrix m (modelStates m)).det| = expected m ∧
      (fun a : Fin 3 => ∑ i : Fin 34, (((literalRows m i).2).val a).val) = exponents m) ∧
    (∃ K : ℕ, ∀ (P : ℝ), 2 ≤ P → ∀ (m : Model)
      (h : Fin (sampleCount m) → Fin 6 → ℝ),
      (∀ t j, |h t j - modelStates m t j| ≤ P ^ (-(K : ℝ))) →
        expected m / 2 ≤ |(minorMatrix m h).det| ∧
          P ^ (-(K : ℝ)) ≤ |(minorMatrix m h).det|) ∧
    (∀ r : ℝ, 0 ≤ r → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P : ℝ), 2 ≤ P → ∀ (m : Model) (v : Fin 6 → ℝ),
        CoreRateWindow m P r v →
        (coreModelStates m v =
          fun t => diagonalState (coreScale m v) (modelStates m t)) ∧
        (Matrix.diagonal (coreScale m v) *
          Matrix.diagonal (fun i => (coreScale m v i)⁻¹) = 1 ∧
          Matrix.diagonal (fun i => (coreScale m v i)⁻¹) *
            Matrix.diagonal (coreScale m v) = 1) ∧
        (matrixEuclideanOpNorm (Matrix.diagonal (coreScale m v)) ≤ P ^ C ∧
          matrixEuclideanOpNorm (Matrix.diagonal (fun i => (coreScale m v i)⁻¹)) ≤ P ^ C) ∧
        ∀ h : Fin (sampleCount m) → Fin 6 → ℝ,
          (∀ t j, |h t j - coreModelStates m v t j| ≤ P ^ (-C)) →
            P ^ (-C) ≤ |(minorMatrix m h).det|) := by
  refine ⟨monomialIndex_card, ?_,
    model_neighborhood_from_table abs_minorMatrix_model,
    quantitative_rate_stability_from_table abs_minorMatrix_model⟩
  intro m
  exact ⟨literalRows_injective m, abs_minorMatrix_model m, rowExponentSums m⟩

end PaperI.PortfolioSlopes

#print axioms PaperI.PortfolioSlopes.abs_minorMatrix_model
#print axioms PaperI.PortfolioSlopes.explicit_minor_lemma
