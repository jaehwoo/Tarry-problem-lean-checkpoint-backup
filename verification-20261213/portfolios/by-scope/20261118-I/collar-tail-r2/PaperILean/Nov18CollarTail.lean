import PaperILean.Nov18CollarFullFixedOrder

noncomputable section
namespace PaperI.CollarVolume

open Set MeasureTheory OrderMIncidence OriginalHaarWindowMeasures CommonNullAssignment
open scoped ENNReal BigOperators

/-- Paper I, lines 2656–2661. Both the small-defect power and the final
conditioning power are chosen before the normal order, assigned phase set,
fixed frame, and long scale. -/
theorem original_collar_volume_all_orders {k : ℕ} (hk : 9≤k)
    (e es rate fs fd u pp sp ws wd wc : ℕ)
    (hCell : PublishedSemialgebraicCellDecomposition) (hPath : PublishedSemialgebraicPathConnectedness)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality) (hQE : PublishedRealSemialgebraicity)
    (hNash : PublishedOneVariableNashRegularity) (hPiece : PublishedPiecewiseNashExtensions)
    (hH : PublishedSemialgebraicHardtTriviality) (hQQE : PublishedQuantitativeRealQE) :
    ∃ defect loss : ℕ, ∀ m : ℕ, 2≤m → m≤k/2 →
      ∀ {ι : Type} [DecidableEq ι] {P L δ : ℝ}, 2≤P → 1≤L → δ≤(P^defect)⁻¹ →
      ∀ (anchor : Fin 6→ℝ) (E W : Set (CoefficientSpace k)) (A : Finset (MvPolynomial (MonomialIndex k) ℝ)),
      (∀ f : E, OriginalCollarPhase (ι:=ι) m f.val anchor P L δ e es rate fs fd u pp sp) →
      MeasurableSet W → (∀ f : E, originalUpperCoefficientPullback f.val anchor∈W) →
      A.card≤ws → (∀ Q∈A, Q.totalDegree≤wd) → PolynomialSignDetermined A W →
      (∀ F∈W, coefficientEuclideanNorm F≤P^(wc:ℝ)) →
      (∀ F∈W, P^(-(wc:ℝ))≤originalHaarPhysicalLeastSingularValue .H3 F) →
      volume E ≤ ENNReal.ofReal (P^loss*L^(-CollarExponentMargins.beta k m)) ∧
      CollarExponentMargins.beta k m =
        SurfaceExponentMargins.scalarH (k-m+2) + CollarExponentMargins.chiR k -
        CollarExponentMargins.chiR (k-m+2) - 6*(k:ℝ)-2 ∧
      CollarExponentMargins.chiR k+4 ≤ CollarExponentMargins.beta k m := by
  classical
  let orders := Finset.Icc 2 (k/2)
  have bound (i : ↥orders) := original_collar_fixed_order hk (Finset.mem_Icc.mp i.property).1
    (by have h := (Finset.mem_Icc.mp i.property).2; omega) e es rate fs fd u pp sp ws wd wc
    hCell hPath hHardt hQE hNash hPiece hH hQQE
  choose d c H using bound
  let defect := ∑ i : ↥orders,d i
  let loss := ∑ i : ↥orders,c i
  refine ⟨defect,loss,?_⟩
  intro m hm hmk ι _ P L δ hP hL hδ anchor E W A X hW hWin hNum hDeg hSign hNorm hPivot
  let i : ↥orders := ⟨m,Finset.mem_Icc.mpr ⟨hm,hmk⟩⟩
  have hd : d i≤defect := Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)
  have hc : c i≤loss := Finset.single_le_sum (fun j _ => Nat.zero_le (c j)) (Finset.mem_univ i)
  have hp0 : 0<P := by linarith
  have hp1 : 1≤P := by linarith
  have hl0 : 0≤L := by linarith
  have hsmall : δ≤(P^(d i))⁻¹ := hδ.trans (inv_anti₀ (pow_pos hp0 _) (pow_le_pow_right₀ hp1 hd))
  obtain ⟨hV,hF,hMargin⟩ := H i hP hL hsmall anchor E W A X hW hWin hNum hDeg hSign hNorm hPivot
  have hD : CollarExponentMargins.degree k m=k-m+2 := rfl
  rw [← hD]
  exact ⟨hV.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp1 hc)
    (Real.rpow_nonneg hl0 _))),hF,hMargin⟩

end PaperI.CollarVolume
