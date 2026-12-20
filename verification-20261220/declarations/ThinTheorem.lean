import ThinConclusion

/-! I3001–3039. Apply the rank-entry exponent only after the common
format, defect and chart exponents have been fixed. The remaining real
null family assertion is geometric. -/
noncomputable section
open Set MeasureTheory RegularIntervalPreparation
open scoped Classical
namespace PaperI.Incidence
open SharpPath GlobalChart OriginalNets RegularMargin RegularSectionDifferential
open MainAssemblyDecember OriginalMomentAssembly IncSurf SurfaceAssembly GaussVolume

theorem physical_from_null
    (cg : SharpDescent.PublishedComplexClebschGordan)
    (hermite : BalancedHermite.PublishedHermiteUniqueness)
    (hBez : PublishedBivariateNonsingularBezout) (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCAD : PublishedCylindricalInitialBandDecomposition) (hCell : PublishedSemialgebraicCellDecomposition)
    (hCover : PublishedFiniteConnectedCover) (hHardt : PublishedCompatibleSemialgebraicHardtTriviality)
    (hPlain : PublishedSemialgebraicHardtTriviality) (hPath : PublishedSemialgebraicPathConnectedness)
    (hQE : PublishedRealSemialgebraicity) (hQuant : PublishedQuantitativeRealQE)
    (hNash : PublishedOneVariableNashRegularity) (hPiece : PublishedPiecewiseNashExtensions)
    (hMono : PublishedOneVariableMonotonicity)
    (hChoice : PublishedSemialgebraicDefinableChoice)
    (hPuiseux : PublishedSemialgebraicPuiseuxTail)
    (k : ℕ) (hk : 14 ≤ k) {p : ℝ}
    (hp : (chi k : ℝ)+3 < p) (hp' : p < (chi k : ℝ)+3+1/16)
    (hn : NullFamilies k hQE) :
    ∃ U V : ℝ, 0 ≤ U ∧ 0 ≤ V ∧
      (∀ {Ap Bp Cnet : ℝ} (D : Family k p Ap Bp Cnet), UniformPhysical D U V) ∧
      (∀ {Cnet : ℝ} (D : Family k p U V Cnet), assignedEvents D ∧ incidence D) := by
  obtain ⟨B,hB,rank⟩ := reduction cg hermite hCAD hCover hQE hChoice hPuiseux k hk hp hp'
  obtain ⟨N,t,h⟩ := thin_uniform hBez hDD hCAD hCell hCover hHardt hPlain hPath hQE
    hQuant hNash hPiece hMono hPuiseux k B hk hB hn
  obtain ⟨a,_,_,run⟩ := rank N
  obtain ⟨U,V,hU,hV,all,main⟩ := run t
  exact ⟨U,V,hU,hV,fun Y => all Y (h a Y),fun Y => main Y (h a Y)⟩

#print axioms physical_from_null
end PaperI.Incidence
