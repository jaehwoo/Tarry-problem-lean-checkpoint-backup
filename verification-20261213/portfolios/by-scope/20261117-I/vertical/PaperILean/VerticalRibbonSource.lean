import PaperILean.VerticalRibbonBaseVolume
import PaperILean.VerticalRibbonLiftedVolume

noncomputable section
namespace PaperI.VerticalRibbon

open Set MeasureTheory CommonNullAssignment WideRibbon
open scoped ENNReal BigOperators

def VerticalGeometricVolumeBounds {k m : ℕ} {hm : 2≤m} {hk : m+2≤k} {P W L : ℝ}
    {se wp pp sp ap hp : ℕ} (C : ℕ)
    (G : VerticalGeometricIncidence k m hm hk P W L se wp pp sp ap hp) : Prop :=
  ∃ Eg Ew : Set (CoefficientSpace k), Eg∪Ew=G.phases ∧
    volume Eg≤ENNReal.ofReal (P^C*verticalAreaAspectScale k m false L W) ∧
    volume Ew≤ENNReal.ofReal (P^C*verticalAreaAspectScale k m true L W) ∧
    ∃ D, D=k-m+2 ∧ VerticalChartWitness D G Eg Ew

/-- The ordinary and weighted coefficient subsets are the inverse images
of their actual chart-majority subsets in the common fixed frame. -/
def OriginalVerticalVolumeBounds {ι : Type} [DecidableEq ι] {k m : ℕ}
    {P W L : ℝ} {e ratePow comparePow fmtSize fmtDegree u pp sp se winSize winDegree winPow : ℕ}
    (hm : 2≤m) (hk : m+2≤k) (C : ℕ)
    (X : OriginalVerticalCoefficientSet ι k m P W L e ratePow comparePow fmtSize fmtDegree u pp sp se
      winSize winDegree winPow) : Prop :=
  let f := fun F : CoefficientSpace k => originalUpperCoefficientPullback F X.anchor
  ∃ Eg Ew : Set (CoefficientSpace k), Eg∪Ew=X.phases ∧
    volume Eg≤ENNReal.ofReal (P^C*verticalAreaAspectScale k m false L W) ∧
    volume Ew≤ENNReal.ofReal (P^C*verticalAreaAspectScale k m true L W) ∧
    ∃ (wp ap hp D : ℕ) (G : VerticalGeometricIncidence k m hm hk P W L se wp pp sp ap hp)
      (Ug Uw : Set (CoefficientSpace k)),
      D=k-m+2 ∧ G.phases=f '' X.phases ∧ Eg=f ⁻¹' Ug ∧ Ew=f ⁻¹' Uw ∧
      VerticalChartWitness D G Ug Uw

theorem vertical_ribbon_volume_fixed_order {k m : ℕ} (hk : 10≤k) (hm : 2≤m) (hmK : m≤k/2)
    (hCells : PublishedSemialgebraicCellDecomposition) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedQuantitativeRealQE) (se wp pp sp ap hp : ℕ) :
    ∃ C : ℕ, ∀ {P W L : ℝ}, 2≤P → 1≤W → W≤L →
      ∀ (G : VerticalGeometricIncidence k m hm (by omega) P W L se wp pp sp ap hp),
        VerticalGeometricVolumeBounds C G := by
  by_cases h : m=2
  · subst m
    exact base_vertical_ribbon_volume hk hCells hHardt hQE se wp pp sp ap hp
  · obtain ⟨r,rfl⟩ : ∃ r : ℕ, m=r+2 := ⟨m-2,by omega⟩
    exact lifted_vertical_ribbon_volume hk (by omega) hmK hCells hHardt hQE se wp pp sp ap hp

theorem vertical_ribbon_volume_uniform_order {k : ℕ} (hk : 10≤k)
    (hCells : PublishedSemialgebraicCellDecomposition) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedQuantitativeRealQE) (se wp pp sp ap hp : ℕ) :
    ∃ C : ℕ, ∀ (m : ℕ) (hm : 2≤m) (hmK : m≤k/2) {P W L : ℝ}, 2≤P → 1≤W → W≤L →
      ∀ (G : VerticalGeometricIncidence k m hm (by omega) P W L se wp pp sp ap hp),
        VerticalGeometricVolumeBounds C G := by
  let M := Finset.Icc 2 (k/2)
  have hA (m : ↥M) :
      ∃ C : ℕ, ∀ {P W L : ℝ}, 2≤P → 1≤W → W≤L →
        ∀ (G : VerticalGeometricIncidence k m.val ((Finset.mem_Icc.mp m.property).1)
          (by have h := (Finset.mem_Icc.mp m.property).2; omega) P W L se wp pp sp ap hp),
          VerticalGeometricVolumeBounds C G :=
    vertical_ribbon_volume_fixed_order hk (Finset.mem_Icc.mp m.property).1
      (Finset.mem_Icc.mp m.property).2 hCells hHardt hQE se wp pp sp ap hp
  choose C hC using hA
  let A := ∑ i : ↥M, C i
  refine ⟨A,?_⟩
  intro m hm hmK P W L hP hW hWL G
  let i : ↥M := ⟨m,Finset.mem_Icc.mpr ⟨hm,hmK⟩⟩
  have hc : C i≤A := Finset.single_le_sum (fun j _ => Nat.zero_le (C j)) (Finset.mem_univ i)
  obtain ⟨Eg,Ew,hE,hOrd,hWeighted,hCharts⟩ := hC i hP hW hWL G
  have hP1 : 1≤P := by linarith
  have hW0 : 0≤W := by linarith
  have hL0 : 0≤L := hW0.trans hWL
  have hScale (w : Bool) : 0≤verticalAreaAspectScale k m w L W := by
    unfold verticalAreaAspectScale
    positivity
  exact ⟨Eg,Ew,hE,hOrd.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP1 hc) (hScale false))),
    hWeighted.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP1 hc) (hScale true))),hCharts⟩

/-- Paper I, I2555–2572, in the original affine coefficient coordinates. -/
theorem original_vertical_ribbon_volume_and_cover {ι : Type} [DecidableEq ι] {k : ℕ} (hk : 10≤k)
    (hCell : PublishedFiniteConnectedCover)
    (hCells : PublishedSemialgebraicCellDecomposition)
    (hPath : PublishedSemialgebraicPathConnectedness)
    (hHardt : PublishedSemialgebraicHardtTriviality)
    (hCompatible : PublishedCompatibleSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity)
    (hQuantQE : PublishedQuantitativeRealQE)
    (hNash : PublishedOneVariableNashRegularity)
    (hPiece : PublishedPiecewiseNashExtensions)
    (e ratePow comparePow fmtSize fmtDegree u pp sp se winSize winDegree winPow : ℕ) :
    ∃ C : ℕ, ∀ (m : ℕ) (hm : 2≤m) (hmK : m≤k/2) {P W L : ℝ}, 2≤P → 1≤W → W≤L →
      ∀ (X : OriginalVerticalCoefficientSet ι k m P W L e ratePow comparePow fmtSize fmtDegree u pp sp se
        winSize winDegree winPow), OriginalVerticalVolumeBounds hm (by omega) C X := by
  obtain ⟨nPow,hN⟩ := uniform_constant_le_power (nullOriginalNormalBudget k)
  obtain ⟨hp,hHaar⟩ := wide_haar_window_uniform k winSize winDegree winPow hCells hPath hCompatible hQE hNash hPiece
  obtain ⟨C,hBound⟩ := vertical_ribbon_volume_uniform_order hk hCells hHardt hQuantQE se
    (e+(u+max nPow (ratePow+2))+e) pp sp (3*(max ratePow comparePow)+e+11) hp
  refine ⟨C,?_⟩
  intro m hm hmK P W L hP hW hWL X
  obtain ⟨G,hG⟩ := X.incidence hm (by omega) hmK hP hW hWL hCell hHardt hQE hNash hPiece (hN P hP)
    (hHaar hP X.window_signs X.window X.window_count X.window_degree X.window_format X.window_norm X.window_pivot)
  obtain ⟨Ug,Uw,hU,hg,hw,D,hD,hChart⟩ := hBound m hm hmK hP hW hWL G
  let f := fun F : CoefficientSpace k => originalUpperCoefficientPullback F X.anchor
  have hMat : (originalUpperLinearMatrix X.anchor).det≠0 := by
    simp [originalUpperLinearMatrix,Matrix.det_fin_three]
  let e := affineCoefficientEquiv k ![X.anchor 2,X.anchor 4,X.anchor 5]
    (originalUpperLinearMatrix X.anchor) hMat
  have hf : Function.Bijective f := e.bijective
  have hEq (U : Set (CoefficientSpace k)) : volume (f ⁻¹' U)=volume U := by
    have he := original_upper_pullback_volume X.anchor (f ⁻¹' U)
    change volume (f '' (f ⁻¹' U)) = _ at he
    rw [Set.image_preimage_eq U hf.surjective] at he
    exact he.symm
  refine ⟨f ⁻¹' Ug,f ⁻¹' Uw,?_,?_,?_,_,_,_,D,G,Ug,Uw,hD,hG,rfl,rfl,hChart⟩
  · rw [← Set.preimage_union,hU,hG,Set.preimage_image_eq _ hf.injective]
  · rwa [hEq]
  · rwa [hEq]

end PaperI.VerticalRibbon
