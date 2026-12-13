import PaperILean.OriginalWideRibbonGeometricInput

/-! Paper I I2516–2532 from the original phase sets, actual selected null
graphs and complete moderate-ribbon certificates. The endpoint area and
all seed, atlas, width and disintegration costs are derived internally. -/

noncomputable section
namespace PaperI.WideRibbon
open Set MeasureTheory CommonNullAssignment
open scoped ENNReal BigOperators

theorem original_wide_ribbon_volume_and_sum {ι : Type} [DecidableEq ι] {k : ℕ} (hk : 10≤k)
    (hCell : PublishedFiniteConnectedCover)
    (hCells : PublishedSemialgebraicCellDecomposition)
    (hPath : PublishedSemialgebraicPathConnectedness)
    (hHardt : PublishedSemialgebraicHardtTriviality)
    (hCompatible : PublishedCompatibleSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity)
    (hQuantQE : PublishedQuantitativeRealQE)
    (hNash : PublishedOneVariableNashRegularity)
    (hPiece : PublishedPiecewiseNashExtensions)
    (e ratePow comparePow fmtSize fmtDegree u pp sp winSize winDegree winPow : ℕ) :
    ∃ C : ℕ,
      (∀ (m : ℕ) (hm : 2≤m) (hmK : m≤k/2) {P w H : ℝ}, 2≤P → 1≤H → H≤w →
        ∀ (X : OriginalWideCoefficientSet ι k m P w H e ratePow comparePow fmtSize fmtDegree u pp sp
          winSize winDegree winPow), WideRibbonVolumeBound k m C P w H X.phases) ∧
      (∀ (m : ℕ) (hm : 2≤m) (hmK : m≤k/2) {P S : ℝ}, 2≤P → 1≤S →
        ∀ (E : ℕ → Set (CoefficientSpace k)),
          (∀ j∈dyadicHeights S, ∃ X : OriginalWideCoefficientSet ι k m P
            (S/(2:ℝ)^j) ((2:ℝ)^j) e ratePow comparePow fmtSize fmtDegree u pp sp winSize winDegree winPow,
            X.phases=E j) →
          (∑ j∈dyadicHeights S, volume (E j))≤ENNReal.ofReal
            (P^C*(1+Real.log S)*S^(-min (transverseExponent k m)
              ((transverseExponent k m+longitudinalExponent k m)/2)))) := by
  obtain ⟨nPow,hN⟩ := uniform_constant_le_power (nullOriginalNormalBudget k)
  obtain ⟨hp,hHaar⟩ := wide_haar_window_uniform k winSize winDegree winPow hCells hPath hCompatible hQE hNash hPiece
  obtain ⟨C,hBound⟩ := wide_ribbon_volume_uniform_order hk hCells hHardt hQuantQE
    (e+max ratePow comparePow+4) (e+e*(2*k)+(u+max nPow (ratePow+2))) pp sp
    (3*(max ratePow comparePow)+e+11) hp
  have hMain (m : ℕ) (hm : 2≤m) (hmK : m≤k/2) {P w H : ℝ}
      (hP : 2≤P) (hH : 1≤H) (hWH : H≤w)
      (X : OriginalWideCoefficientSet ι k m P w H e ratePow comparePow fmtSize fmtDegree u pp sp
        winSize winDegree winPow) : WideRibbonVolumeBound k m C P w H X.phases := by
    obtain ⟨G,hG⟩ := X.incidence hm (by omega) hP hH hWH hCell hHardt hQE hNash hPiece (hN P hP)
      (hHaar hP X.window_signs X.window X.window_count X.window_degree X.window_format X.window_norm X.window_pivot)
    have h := hBound m hm hmK hP hH hWH G
    unfold WideRibbonVolumeBound at h ⊢
    rw [hG,original_upper_pullback_volume] at h
    exact h
  refine ⟨C,hMain,?_⟩
  intro m hm hmK P S hP hS E hE
  apply wide_ribbon_dyadic_sum_source k m hS (by positivity) (fun j => volume (E j))
  intro j hj
  obtain ⟨X,hEq⟩ := hE j hj
  rw [← hEq]
  have hH : 1≤(2:ℝ)^j := one_le_pow₀ (by norm_num)
  have hs : (2:ℝ)^j≤Real.sqrt S := (mem_dyadicHeights hS j).mp hj
  have hW : (2:ℝ)^j≤S/(2:ℝ)^j := by
    apply (le_div_iff₀ (by positivity : 0<(2:ℝ)^j)).mpr
    have hh := mul_le_mul hs hs (zero_le_one.trans hH) (Real.sqrt_nonneg _)
    simpa only [← pow_two,Real.sq_sqrt (zero_le_one.trans hS)] using hh
  exact hMain m hm hmK hP hH hW X

end PaperI.WideRibbon
