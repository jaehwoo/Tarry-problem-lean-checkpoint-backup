import PaperILean.Nov18CollarOriginalPoint
import PaperILean.Nov18CollarTagDomains
import PaperILean.Nov18CollarOuter

noncomputable section
namespace PaperI.CollarVolume

open Set MeasureTheory CollarH3 CollarNet WideRibbon OrderMSlice OrderMIncidence
open OriginalHaarWindowMeasures CommonNullAssignment
open scoped ENNReal

/-- Independent of the realization of the native full graph restoration.
The membership and section estimates apply to the same actual tagged point. -/
theorem fixed_order_from_tags {k m D : ℕ} (hk : 9≤k) (hm : 2≤m) (hmk : 2*m≤k) (hD : 6≤D)
    (e es rate fs fd u pp sp ws wd wc : ℕ)
    (hCell : PublishedSemialgebraicCellDecomposition) (hPath : PublishedSemialgebraicPathConnectedness)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality) (hQE : PublishedRealSemialgebraicity)
    (hNash : PublishedOneVariableNashRegularity) (hPiece : PublishedPiecewiseNashExtensions)
    (hTags : ∀ me b w : ℕ, ∃ v : ℕ, ∀ {P L : ℝ}, 2≤P → 1≤L →
      Nonempty (NativeTags k m D hm (by omega) hD pp sp es me b w v P L)) :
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
  obtain ⟨me,b,w,hPoint⟩ := selected_original_point hk hD es u sp
  obtain ⟨v,hV⟩ := hTags me b w
  obtain ⟨s,hCount⟩ := validTags_card (k:=k) (by omega) (es+1) me
  obtain ⟨j,hJ⟩ := uniform_constant_le_power (4*(k.factorial:ℝ)^4)
  obtain ⟨h,hH⟩ := original_h3_cap k ws wd wc hCell hPath hHardt hQE hNash hPiece
  let j₀ := j + pp*4
  refine ⟨es+me,s+j₀+(e+1)+v+(3*e+2)+h,?_⟩
  intro ι _ P L δ hP hL hδ anchor E W A data hW hWin hSize hDeg hFmt hNorm hPivot
  obtain ⟨T⟩ := hV hP hL
  have hp : 0<P := by linarith
  have hj : 4*(k.factorial:ℝ)^4*(P^pp)^4≤P^j₀ := by
    rw [show P^j₀ = P^j*(P^pp)^4 by simp only [j₀,pow_add,pow_mul]]
    exact mul_le_mul_of_nonneg_right (hJ P hP) (by positivity)
  have hCard : (Fintype.card (RoundedTag k es me P L) : ℝ) ≤ P^s*L^(5*k-1) := by
    simpa only [RoundedTag,Fintype.card_coe] using hCount hP hL
  have hVolume := original_collar_outer hk hm hmk hP hL anchor E data T.domain T.measurable W hW hWin
    (P^pp) (by positivity) s j₀ v h hCard hj T.section_bound T.regular
    (hH hP A W hSize hDeg hFmt hNorm hPivot) (by
      intro f q hq
      let X := data f
      obtain ⟨_,_,_,hRows,hPhys⟩ := X.physical_endpoint hP hm (by omega) q hq
      obtain ⟨z,hz,ha,hQuad,hSc⟩ := hPoint hP hδ X q hq hPhys
      let t : RoundedTag k es me P L := ⟨z,hz⟩
      exact ⟨t,T.matching t ha (X.normalizedCoefficients q) (X.normalizedGraph q) hRows hPhys hQuad hSc⟩)
  exact ⟨hVolume.1,(collar_beta_formula_margin hk hm hmk).1,hVolume.2⟩

/-- The six physical graph coordinates specified by the quadratic Taylor jet
already give the source volume and exponent under the original sheet assumptions. -/
theorem original_collar_fixed_order_six {k m : ℕ} (hk : 9≤k) (hm : 2≤m) (hmk : 2*m≤k)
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
    exact fun me b w => base_native_tags (by omega) pp sp es me b w hCell hH hQQE
  | succ r =>
    apply fixed_order_from_tags hk hm hmk (D:=k-(r+1)) (by omega) e es rate fs fd u pp sp ws wd wc
      hCell hPath hHardt hQE hNash hPiece
    exact fun me b w => lifted_native_tags (by omega) (by omega) (by omega) (by omega) (by omega)
      pp sp es me b w hCell hH hQQE

end PaperI.CollarVolume
