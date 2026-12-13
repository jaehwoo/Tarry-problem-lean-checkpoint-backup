import PaperILean.Nov17GaussFiniteBudgets
import PaperILean.Nov17GaussVolumeWhole

namespace PaperI.GaussVolume

open Set MeasureTheory GaussAtlas GaussWidths GaussScaleConversion
open scoped ENNReal

abbrev GaussNormalOrder (k : ℕ) := ↥(Finset.Icc 2 (k/2))

structure GaussCoefficientVolumeFormat where
  preparationExponent : ℕ
  endpointExponent : ℕ
  windowSize : ℕ
  windowDegree : ℕ
  windowExponent : ℕ
  schema : GaussCenterlineSchema

/-- The actual chart subsets and their full coefficient measures for
one normal order at fixed numerical budgets. -/
def OriginalGaussCoefficientVolumeAt (k m b : ℕ) (format : GaussCoefficientVolumeFormat)
    (hmk : m ≤ k / 2) (E C : ℕ) : Prop :=
  ∀ (P L W : ℝ), 2 ≤ P → 1 ≤ W → W ≤ L →
    ∀ (bounds : GaussModelBoundCoordinates → MvPolynomial (GaussCutPhaseParam k) ℝ)
      (Bphys : PositiveFrame) (shape : Fin 3 → ℝ) (s : OriginalGaussWindowBounds) (Tcut : ℝ),
      s.defectOut ≤ (P^E)⁻¹ → 0 ≤ s.normalOut → 0 ≤ s.curvatureOut →
      ∀ (G : GaussAssignedVolumeGeometry k m P L W format.preparationExponent format.endpointExponent
          bounds Bphys shape s Tcut format.schema)
        (Uwin : GaussFixedPhaseWindow k P format.windowSize format.windowDegree format.windowExponent),
        (∀ F ∈ G.phases, StoppedGaussModelBounds bounds
          (gaussCutPhaseParams F 0 Bphys s shape 0 0 0 Tcut) (P^b)) →
        (∀ F ∈ G.phases, originalUpperCoefficientPullback F G.anchor ∈ Uwin.phases) →
        ∃ Eg Ew : Set (CoefficientSpace k),
          Eg ∪ Ew = (fun F => originalUpperCoefficientPullback F G.anchor) '' G.phases ∧
          (∀ F ∈ Eg, G.UsesChart hmk false F) ∧ (∀ F ∈ Ew, G.UsesChart hmk true F) ∧
          volume Eg ≤ ENNReal.ofReal (P^C * ((L*W)^(-beta k m)*(L/W)^(-gammaGrid k))) ∧
          volume Ew ≤ ENNReal.ofReal (P^C * ((L*W)^(-beta k m)*(L/W)^(-gammaWeighted k m))) ∧
          0 < gammaGrid k ∧ 0 < gammaWeighted k m ∧ beta k 2 ≤ beta k m ∧
          GaussExponentMargins.chiR k + 2 < beta k m ∧
            (10 ≤ k → GaussExponentMargins.chiR k + 4 < beta k m)

private theorem originalGaussCoefficientVolumeAt_mono
    {k m b : ℕ} {format : GaussCoefficientVolumeFormat}
    {hmk : m ≤ k / 2} {E E' C C' : ℕ} (hE : E ≤ E') (hC : C ≤ C') :
    OriginalGaussCoefficientVolumeAt k m b format hmk E C →
    OriginalGaussCoefficientVolumeAt k m b format hmk E' C' := by
  intro H P L W hP hW hWL bounds Bphys shape s Tcut hDef hN hR G Uwin hBounds hWindow
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hW0 : 0 < W := zero_lt_one.trans_le hW
  have hL0 : 0 < L := hW0.trans_le hWL
  have hDef' : s.defectOut ≤ (P^E)⁻¹ :=
    hDef.trans ((inv_le_inv₀ (pow_pos hP0 _) (pow_pos hP0 _)).2 (pow_le_pow_right₀ hP1 hE))
  obtain ⟨Eg,Ew,hUnion,hGrid,hWeighted,hGridVolume,hWeightedVolume,hMargins⟩ :=
    H P L W hP hW hWL bounds Bphys shape s Tcut hDef' hN hR G Uwin hBounds hWindow
  have hScale (z : ℝ) : ENNReal.ofReal (P^C * ((L*W)^(-beta k m)*(L/W)^z)) ≤
      ENNReal.ofReal (P^C' * ((L*W)^(-beta k m)*(L/W)^z)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP1 hC) (by positivity))
  exact ⟨Eg,Ew,hUnion,hGrid,hWeighted,hGridVolume.trans (hScale _),
    hWeightedVolume.trans (hScale _),hMargins⟩

/-- I2745–2765 with one defect threshold and one volume loss across every
permitted normal order and its finite set of original assignment formats. -/
theorem published_original_gauss_coefficient_volume_uniform
    (k b : ℕ) (hk : 6 ≤ k)
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCell : PublishedSemialgebraicCellDecomposition)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality)
    (hPath : PublishedSemialgebraicPathConnectedness)
    (hQE : PublishedRealSemialgebraicity) (hQuant : PublishedQuantitativeRealQE)
    (hNash : PublishedOneVariableNashRegularity) (hPiece : PublishedPiecewiseNashExtensions) :
    ∃ E : ℕ, 0 < E ∧
      ∀ (Tag : GaussNormalOrder k → Type) [∀ i, Finite (Tag i)]
        (format : ∀ i, Tag i → GaussCoefficientVolumeFormat),
      ∃ C : ℕ, ∀ (i : GaussNormalOrder k) (t : Tag i),
        OriginalGaussCoefficientVolumeAt k i.val b (format i t) (Finset.mem_Icc.mp i.property).2 E C := by
  classical
  let Goal (i : GaussNormalOrder k) (a : GaussCoefficientVolumeFormat) (E C : ℕ) : Prop :=
    OriginalGaussCoefficientVolumeAt k i.val b a (Finset.mem_Icc.mp i.property).2 E C
  have hFixed (i : GaussNormalOrder k) :
      ∃ E : ℕ, 0 < E ∧ ∀ a : GaussCoefficientVolumeFormat, ∃ C : ℕ, Goal i a E C := by
    have hi := Finset.mem_Icc.mp i.property
    obtain ⟨E,hE,h⟩ :=
      published_original_gauss_coefficient_volume_fixed k i.val b hk hi.1 hi.2
        hDD hCell hHardt hPath hQE hQuant hNash hPiece
    exact ⟨E,hE,fun a => h a.preparationExponent a.endpointExponent
      a.windowSize a.windowDegree a.windowExponent a.schema⟩
  have hMono (i : GaussNormalOrder k) (a : GaussCoefficientVolumeFormat)
      {E E' C C' : ℕ} (hE : E ≤ E') (hC : C ≤ C') : Goal i a E C → Goal i a E' C' :=
    originalGaussCoefficientVolumeAt_mono hE hC
  exact finite_gauss_budgets hFixed hMono

end PaperI.GaussVolume
