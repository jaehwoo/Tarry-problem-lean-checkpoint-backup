import PaperILean.Nov17GaussVolumeSelection
import PaperILean.Nov17GaussVolumeNormalizedPoint
import PaperILean.Nov17GaussConditionPowers
import PaperILean.Nov17GaussActualNearModel

/-! The original stopped outer data give the literal model, slice and
numbers used by the Gauss volume atlas. -/

noncomputable section
namespace PaperI.GaussVolume

open Set Filter GaussAtlas StrongAtlasActualConstantColumn GaussWidths OrderMSlice OrderMIncidence
open StrongAtlasFixedQuotientAlgebra (zeroInsert)
open StrongAtlasFixedQuotientInterfaces (zeroIndex)
open scoped Topology

structure StoppedGaussModelBounds {k : ℕ}
    (bounds : GaussModelBoundCoordinates→MvPolynomial (GaussCutPhaseParam k) ℝ)
    (p : GaussCutPhaseParam k→ℝ) (Q : ℝ) : Prop where
  norm_upper : MvPolynomial.eval p (bounds 0)≤Q
  parameter_upper : MvPolynomial.eval p (bounds 1)≤Q
  normal_lower : Q⁻¹≤MvPolynomial.eval p (bounds 3)
  curvature_lower : Q⁻¹≤MvPolynomial.eval p (bounds 4)
  determinant_lower : Q⁻¹≤MvPolynomial.eval p (bounds 5)
  normal_upper : MvPolynomial.eval p (bounds 6)≤Q

private theorem inverse_abs_le_of_bound {x Q : ℝ} (hQ : 0<Q) (h : Q⁻¹≤|x|) :
    x≠0 ∧ |x⁻¹|≤Q := by
  have hx := (inv_pos.mpr hQ).trans_le h
  exact ⟨abs_pos.mp hx,by simpa only [abs_inv, inv_inv] using inv_anti₀ (inv_pos.mpr hQ) h⟩

/-- Uniform reference budget, fixed before the phase, applied to each
authorized outer stopped lift. The reference slope is uniformly bounded
by the original signed direction construction. -/
theorem original_stopped_gauss_atlas_inputs (k m b : ℕ) (hk : 6≤k) (hm : 2≤m) (hmk : m≤k/2) :
    ∃ h : ℕ, b≤h ∧
    ∀ (P : ℝ), 2≤P →
      let B := P^(2*b+1)
      let H := P^h
      1≤B ∧ 1≤H ∧ 2*B≤H ∧ B≤P^h ∧
    ∀ (F : CoefficientSpace k) (x : PhysicalSpace) (Bphys : PositiveFrame) (shape : Fin 3→ℝ)
      (s : OriginalGaussWindowBounds) (ρ : ℝ)
      (bounds : GaussModelBoundCoordinates→MvPolynomial (GaussCutPhaseParam k) ℝ)
      (p : GaussCutPhaseParam k→ℝ) (a w : OriginalGaussPlane) (dir : Fin 4) (T : ℝ),
      |T|≤P^b → s.defectOut≤ρ → ρ≤1 → ρ≤pivotComparisonRadius k (m-1) H →
      0≤s.normalOut → 0≤s.curvatureOut →
      StoppedGaussModelBounds bounds p (P^b) →
      w∈originalGaussRegularRootSet F (m-1) (a 0) (a 1) →
      gaussOriginalOuter F (m-1) x Bphys shape s
        (gaussModelsAt (gaussStoppedQuadraticFamily k (m-1) bounds) p) a w →
      let g := originalGaussLiftFrame (n:=m-1) F a w
      let J := originalUpperCoefficientPullback F g
      let Jfull := stoppedAtlasCoefficients k J
      regularGaussPhase k (m-1) Jfull ∧
      (∀ i, J (rowIndex .gauss hm (by omega) i)=0) ∧
      coefficientEuclideanNorm J≤P^(b+1) ∧
      gaussRootNormalPivot F (m-1) a w≠0 ∧ gaussRootFirstCurvature F (m-1) a w≠0 ∧
      |(gaussRootNormalPivot F (m-1) a w)⁻¹|≤completeComparisonSize k (m-1) H ∧
      |(gaussRootFirstCurvature F (m-1) a w)⁻¹|≤completeComparisonSize k (m-1) H ∧
      Nonempty (GaussEndpointAtlasModel k m Jfull dir T H B ρ) := by
  obtain ⟨h,hbh,hRef⟩ := matched_stopped_reference_power k b (by omega)
  refine ⟨h,hbh,?_⟩
  intro P hP B H
  have hP0 : 0<P := by linarith
  have hP1 : 1≤P := by linarith
  have hbH : P^b≤H := pow_le_pow_right₀ hP1 hbh
  obtain ⟨hH,hB,hBH,hQ⟩ := hRef P hP
  refine ⟨hB,hH,hBH,by linarith,?_⟩
  intro F x Bphys shape s ρ bounds p a w dir T hT hDef hρOne hRadius hκWin hrWin hBounds hRoot hOuter g J Jfull
  have hn : 1≤m-1 := by omega
  obtain ⟨M,hM,hNear,hTests⟩ := gaussStoppedOuter_atlasDefect F x Bphys shape s bounds p a w hOuter
  obtain ⟨v,_,_,_,hV,hMnorm,hMSlice,hExact,hStop,hκL,hκU,hrL,hrU,hΔL,hΔU⟩ :=
    gaussStoppedModel_atlasInput hn bounds p M hM
  have hκroot : gaussRootNormalPivot F (m-1) a w≠0 := abs_pos.mp (hκWin.trans_lt hTests.normal.1)
  have hrroot : gaussRootFirstCurvature F (m-1) a w≠0 := abs_pos.mp (hrWin.trans_lt hTests.curvature.1)
  obtain ⟨_,hRows⟩ := gauss_selected_endpoint_normalized hm (by omega) F a w hRoot hκroot hrroot
  have hSlice := (physicalGaussSlice_iff_disintegration_rows hm (by omega) J).mpr hRows
  have hκRaw := actual_gauss_lift_raw_pivots hn F a w hRoot hκroot hrroot
  have hκ' : normalPivotLinear k (m-1) Jfull≠0 := by rw [hκRaw.1]; exact hκroot
  have hν' : gaussNumeratorLinear k (m-1) Jfull≠0 := by
    intro hc
    apply hrroot
    rw [hκRaw.2,hc,neg_zero,zero_div]
  obtain ⟨v',hW',_⟩ := (gauss_quadratic_family_fiber k (gaussStoppedModelWindow (m-1) bounds) p M).mp hM
  have hWin : 0≤MvPolynomial.eval p (bounds 0) ∧
      (∑ i, (M i)^2)≤(MvPolynomial.eval p (bounds 0))^2 := ⟨hW'.1,hW'.2.1⟩
  have hMnormEuclidean : coefficientEuclideanNorm M≤P^b := by
    exact ((Real.sqrt_le_sqrt hWin.2).trans_eq (Real.sqrt_sq hWin.1)).trans hBounds.norm_upper
  have hNearEuclidean : coefficientEuclideanNorm (J-M)≤1 :=
    hTests.defect.le.trans (hDef.trans hρOne)
  have hNorm : coefficientEuclideanNorm J≤P^(b+1) := by
    apply (coefficientEuclideanNorm_sub_le J M).trans
    have hPow : 1≤P^b := one_le_pow₀ hP1
    rw [pow_succ]
    have hTwo := mul_le_mul_of_nonneg_left hP (by positivity : 0≤P^b)
    linarith only [hNearEuclidean,hMnormEuclidean,hPow,hTwo]
  have hInvPow : H⁻¹≤(P^b)⁻¹ := inv_anti₀ (pow_pos hP0 b) hbH
  obtain ⟨_,_,hInvκ,hInvR⟩ := stopped_gauss_outer_inverse_pivots hn F x Bphys shape s bounds p a w hRoot hOuter
    hκWin hrWin H hH (hBounds.norm_upper.trans hbH)
    (hInvPow.trans hBounds.normal_lower) (hInvPow.trans hBounds.curvature_lower) (hDef.trans hRadius) hSlice
  refine ⟨⟨hSlice,hκ',hν'⟩,hRows,hNorm,hκroot,hrroot,hInvκ,hInvR,?_⟩
  have hEvalκ : (P^b)⁻¹≤|profileValue (stoppedAtlasProfile M) 0 m| := by
    have he : m-1+1=m := by omega
    rw [← he] at ⊢
    exact hBounds.normal_lower.trans hκL
  have hκU' : |profileValue (stoppedAtlasProfile M) 0 m|≤H := by
    simpa only [show m-1+1=m by omega] using hκU.trans (hBounds.normal_upper.trans hbH)
  obtain ⟨hκne,hκinv⟩ := inverse_abs_le_of_bound (pow_pos hP0 b) hEvalκ
  obtain ⟨hr,hri⟩ := inverse_abs_le_of_bound (pow_pos hP0 b) (hBounds.curvature_lower.trans hrL)
  obtain ⟨A,B',C,hQeq,hA,hB',hC,hQdet,hBasis,hRef',hRefI,hData⟩ :=
    hQ dir T (v 0) (v 2) hr hT ((hV 0).trans hBounds.parameter_upper) hri
      ((hV 2).trans hBounds.parameter_upper) (hBounds.determinant_lower.trans hΔL)
  exact ⟨⟨stoppedAtlasCoefficients k M,stoppedAtlasProfile M,v 0,0,v 2,v 5,v 6,0,A,B',C,
    hr,hExact,hQeq,hMSlice,hNear.le.trans hDef,hStop,hκne,hA,hB',hC,hQdet,hκU',hκinv.trans hbH,
    hri.trans hbH,hMnorm.trans (hBounds.norm_upper.trans hbH),hBasis,hRef',hRefI,
    fun _ => hData⟩⟩

end PaperI.GaussVolume
