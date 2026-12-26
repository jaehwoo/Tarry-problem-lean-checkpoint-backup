import RealNullAtlas
import WindowFixed

/-! I3001–3039. Fixed RQ incidence and physical incidence at γ = 0,
including all subpredicates and all fixed nonnegative weights.
Only the named published results remain as theorem hypotheses. -/
noncomputable section
open Set MeasureTheory RegularIntervalPreparation
open scoped Classical
namespace PaperI.Incidence
open SharpPath GlobalChart OriginalNets RegularMargin RegularSectionDifferential
open MainAssemblyDecember OriginalMomentAssembly IncSurf SurfaceAssembly GaussVolume

open FullParentCore

theorem coefficient_incidence_verified
    (hIFT : PublishedQuantitativeHolomorphicImplicitFunction)
    (hCauchy : PublishedPolydiscCauchyEstimates)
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
    : FixedIncidence k p ∧
      ∃ U V : ℝ, 0 ≤ U ∧ 0 ≤ V ∧
        (∀ {Ap Bp Cnet : ℝ} (D : Family k p Ap Bp Cnet), UniformPhysical D U V) ∧
        (∀ {Cnet : ℝ} (D : Family k p U V Cnet), assignedEvents D ∧ incidence D) := by
  have hn := null_families k hIFT hCauchy hQE hPlain hCell hHardt hPath
  exact ⟨fixed_from_null cg hermite hBez hDD hCAD hCell hCover hHardt hPlain hPath hQE hQuant
    hNash hPiece hMono hChoice hPuiseux k hk hp hp' hn,
    physical_from_null cg hermite hBez hDD hCAD hCell hCover hHardt hPlain hPath hQE hQuant
    hNash hPiece hMono hChoice hPuiseux k hk hp hp' hn⟩

#print axioms coefficient_incidence_verified
end PaperI.Incidence
