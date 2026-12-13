import PaperILean.Nov18OriginalHaarWindows
import PaperILean.Nov18CollarVaryingFormats

noncomputable section
namespace PaperI.CollarVolume
open Set MeasureTheory OriginalHaarWindowMeasures
open scoped ENNReal

/-- Quantification directly over the original fixed-label phases. The common
Haar window is constructed, and no measurable choice of collar is required. -/
theorem supplied_collar_volume {k : ℕ} (hk : 9≤k) (z rate u pp sp wc : ℕ)
    (hCell : PublishedSemialgebraicCellDecomposition) (hPath : PublishedSemialgebraicPathConnectedness)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality) (hQE : PublishedRealSemialgebraicity)
    (hNash : PublishedOneVariableNashRegularity) (hPiece : PublishedPiecewiseNashExtensions)
    (hH : PublishedSemialgebraicHardtTriviality) (hQQE : PublishedQuantitativeRealQE) :
    ∃ defect loss : ℕ, ∀ m : ℕ, 2≤m → m≤k/2 →
      ∀ {ι : Type} [DecidableEq ι] {P L δ : ℝ}, 2≤P → 1≤L → δ≤(P^defect)⁻¹ →
      ∀ (anchor : Fin 6→ℝ) (E : Set (CoefficientSpace k)),
      (∀ F∈E, ∃ e≤z, ∃ es≤z, ∃ fs≤z, ∃ fd≤z, Nonempty (OriginalCollarPhase (ι:=ι) m F anchor P L δ e es rate fs fd u pp sp)) →
      (∀ F∈E, coefficientEuclideanNorm (originalUpperCoefficientPullback F anchor)≤P^wc) →
      (∀ F∈E, (P^wc)⁻¹≤originalHaarPhysicalLeastSingularValue .H3 (originalUpperCoefficientPullback F anchor)) →
      volume E ≤ ENNReal.ofReal (P^loss*L^(-CollarExponentMargins.beta k m)) ∧
      CollarExponentMargins.beta k m =
        SurfaceExponentMargins.scalarH (k-m+2)+CollarExponentMargins.chiR k-
        CollarExponentMargins.chiR (k-m+2)-6*(k:ℝ)-2 ∧
      CollarExponentMargins.chiR k+4 ≤ CollarExponentMargins.beta k m := by
  classical
  obtain ⟨s,d,hWindow⟩ := uniform_original_pivot_windows k .H3 hQE
  obtain ⟨defect,loss,hVolume⟩ := original_collar_volume_bounded_budgets hk
    z rate u pp sp s d wc hCell hPath hHardt hQE hNash hPiece hH hQQE
  refine ⟨defect,loss,?_⟩
  intro m hm hmk ι _ P L δ hP hL hδ anchor E hData hNorm hPivot
  let W := originalPivotWindow (k:=k) .H3 (P^wc) (P^wc)⁻¹
  obtain ⟨A,hA,hd,hs,hW⟩ := hWindow (P^wc) (P^wc)⁻¹
  have hneg : P^(-(wc:ℝ))=(P^wc)⁻¹ := by rw [Real.rpow_neg (by linarith : 0≤P),Real.rpow_natCast]
  exact hVolume m hm hmk hP hL hδ anchor E W A hData hW
    (fun F hF => ⟨hNorm F hF,hPivot F hF⟩) hA hd hs
    (fun F hF => by rw [Real.rpow_natCast]; exact hF.1) (fun F hF => hneg ▸ hF.2)

end PaperI.CollarVolume
