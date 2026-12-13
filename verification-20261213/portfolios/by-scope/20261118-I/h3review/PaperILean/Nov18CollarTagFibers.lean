import PaperILean.Nov18CollarFibers
import PaperILean.Nov18CollarMap
import PaperILean.OriginalWideRibbonGeometryRanges

noncomputable section
namespace PaperI.CollarH3

open Set CollarNet CollarVolume ParentLift NullSlice WideRibbon StrongAtlasActualConstantColumn
open DerivativeAtlasClosure (parentAtlas)
open OrderMIncidence OriginalHaarWindowMeasures
open scoped ENNReal

theorem base_tag_fibers {k : ℕ} (hD : 6≤k)
    (hCell : PublishedSemialgebraicCellDecomposition) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedQuantitativeRealQE) :
    ∃ N : ℕ, ∀ (S : Seed) (V : Set (CoefficientSpace k)),
      let raw := baseAtlas k hD false (tangentMap S) (centeredGraphRoot k)
      S.Centered → S.Smooth (2*k+1) → S.jac 0≠0 →
      (∀ F∈V, WideRegularPoint 2 F ∧ (fderiv ℝ raw F).det≠0) →
      ∀ y, (V ∩ raw ⁻¹' {y}).encard≤N := by
  obtain ⟨N,hN⟩ := base_fixed_fibers hD false hCell hHardt hQE
  refine ⟨N,?_⟩
  intro S V
  dsimp only
  intro hc hs hj
  have ho := Seed.smooth_lower hs (show 1≤2*k+1 by omega)
  obtain ⟨M,hm⟩ := collarMatrix_equiv ho hj
  exact hN _ M V (tangentMap_center hc) (hm ▸ tangentMap_derivative ho) (tangentMap_smooth hs)

theorem lifted_tag_fibers {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r)
    (hord : k+2≤2*(k-r)) (hCell : PublishedSemialgebraicCellDecomposition)
    (hHardt : PublishedSemialgebraicHardtTriviality) (hQE : PublishedQuantitativeRealQE) :
    ∃ N : ℕ, ∀ (S : Seed) (V : Set (CoefficientSpace k)),
      let D := k-r
      let Γ := centeredGraphRoot D
      let ψ := tangentMap S
      let raw := parentAtlas k r hr (derivativeAtlas k r hrk hD false ψ Γ) (Γ ∘ graphParameters k r hrk) ψ
      S.Centered → S.Smooth (2*D+1) → S.jac 0≠0 →
      (∀ F∈V, WideRegularPoint (r+2) F ∧ (fderiv ℝ raw F).det≠0) →
      ∀ y, (V ∩ raw ⁻¹' {y}).encard≤N := by
  obtain ⟨N,hN⟩ := lifted_fixed_fibers hr hrk hD hord false hCell hHardt hQE
  refine ⟨N,?_⟩
  intro S V
  dsimp only
  intro hc hs hj
  have ho := Seed.smooth_lower hs (show 1≤2*(k-r)+1 by omega)
  obtain ⟨M,hm⟩ := collarMatrix_equiv ho hj
  exact hN _ M V (tangentMap_center hc) (hm ▸ tangentMap_derivative ho) (tangentMap_smooth hs)

/-- The H₃ aperture is uniform over the original physical window and left coset. -/
theorem original_h3_cap (k s D c : ℕ)
    (hCell : PublishedSemialgebraicCellDecomposition) (hPath : PublishedSemialgebraicPathConnectedness)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality) (hQE : PublishedRealSemialgebraicity)
    (hNash : PublishedOneVariableNashRegularity) (hPiece : PublishedPiecewiseNashExtensions) :
    ∃ hp : ℕ, ∀ {P : ℝ}, 2≤P → ∀ (A : Finset (MvPolynomial (MonomialIndex k) ℝ))
      (W : Set (CoefficientSpace k)), A.card≤s → (∀ q∈A,q.totalDegree≤D) → PolynomialSignDetermined A W →
      (∀ F∈W, coefficientEuclideanNorm F≤P^(c:ℝ)) →
      (∀ F∈W, P^(-(c:ℝ))≤originalHaarPhysicalLeastSingularValue .H3 F) →
      ∀ J g₀, subgroupHaar .H3 (orbitCosetWindow .H3 W J g₀ false)≤ENNReal.ofReal (P^hp) := by
  obtain ⟨K,b,_,_,h⟩ := exact_haar_window_bounds hCell hPath hHardt hQE hNash hPiece k s D c
  obtain ⟨e,he⟩ := uniform_constant_le_power K
  obtain ⟨l,hl⟩ := exists_nat_ge b
  refine ⟨e+l,?_⟩
  intro P hP A W hcount hdeg hfmt hnorm hpiv J g₀
  have hh := h .H3 A W hcount hdeg hfmt P hP hnorm hpiv J g₀ false (by simp)
  exact hh.trans (ENNReal.ofReal_le_ofReal (by
    rw [pow_add]
    exact mul_le_mul (he P hP) (by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hl)
      (by positivity) (by positivity)))

end PaperI.CollarH3
