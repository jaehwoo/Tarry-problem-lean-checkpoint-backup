import PaperILean.Nov18CollarFixedOrder
import PaperILean.Nov18CollarFullTagDomains

noncomputable section
namespace PaperI.CollarVolume

open Set MeasureTheory CollarH3 CollarNet WideRibbon OrderMSlice OrderMIncidence
open OriginalHaarWindowMeasures CommonNullAssignment
open scoped ENNReal

/-- I2656–2661 with the source normal order fixed. The actual domains used in
the incidence estimate restore the entire triangular lower graph block before
deletion of the four physical null normalization coordinates. -/
theorem original_collar_fixed_order {k m : ℕ} (hk : 9≤k) (hm : 2≤m) (hmk : 2*m≤k)
    (e es rate fs fd u pp sp ws wd wc : ℕ)
    (hCell : PublishedSemialgebraicCellDecomposition) (hPath : PublishedSemialgebraicPathConnectedness)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality) (hQE : PublishedRealSemialgebraicity)
    (hNash : PublishedOneVariableNashRegularity) (hPiece : PublishedPiecewiseNashExtensions)
    (hH : PublishedSemialgebraicHardtTriviality) (hQQE : PublishedQuantitativeRealQE) :
    ∃ defect loss : ℕ, ∀ {ι : Type} [DecidableEq ι] {P L δ : ℝ}, 2≤P → 1≤L → δ≤(P^defect)⁻¹ →
      ∀ (anchor : Fin 6→ℝ) (E W : Set (CoefficientSpace k)) (A : Finset (MvPolynomial (MonomialIndex k) ℝ)),
      (∀ f : E, OriginalCollarPhase (ι:=ι) m f.val anchor P L δ e es rate fs fd u pp sp) →
      MeasurableSet W → (∀ f : E, originalUpperCoefficientPullback f.val anchor∈W) →
      A.card≤ws → (∀ Q∈A, Q.totalDegree≤wd) → PolynomialSignDetermined A W →
      (∀ F∈W, coefficientEuclideanNorm F≤P^(wc:ℝ)) →
      (∀ F∈W, P^(-(wc:ℝ))≤originalHaarPhysicalLeastSingularValue .H3 F) →
      volume E ≤ ENNReal.ofReal (P^loss*L^(-CollarExponentMargins.beta k m)) ∧
      CollarExponentMargins.beta k m =
        SurfaceExponentMargins.scalarH (CollarExponentMargins.degree k m) + CollarExponentMargins.chiR k -
          CollarExponentMargins.chiR (CollarExponentMargins.degree k m) - 6*(k:ℝ)-2 ∧
      CollarExponentMargins.chiR k+4 ≤ CollarExponentMargins.beta k m := by
  rcases m with _|_|r
  · omega
  · omega
  cases r with
  | zero =>
    apply fixed_order_from_tags hk hm hmk (D:=k) (by omega) e es rate fs fd u pp sp ws wd wc
      hCell hPath hHardt hQE hNash hPiece
    exact fun me b w => base_full_native_tags (by omega) pp sp es me b w hCell hH hQQE
  | succ r =>
    apply fixed_order_from_tags hk hm hmk (D:=k-(r+1)) (by omega) e es rate fs fd u pp sp ws wd wc
      hCell hPath hHardt hQE hNash hPiece
    exact fun me b w => lifted_full_native_tags (by omega) (by omega) (by omega) (by omega) (by omega)
      pp sp es me b w hCell hH hQQE

end PaperI.CollarVolume
