import WindowRaw
import GridPacking
import CoefficientIncidence

/-! I3001–3039. The fixed family uses the original affine data.
It suffices to give the packing bound for M = 2. All fixed powers
in the stopped window are chosen before the constants in the estimate. -/
noncomputable section
open Set MeasureTheory RegularIntervalPreparation
open scoped Classical
namespace PaperI.Incidence
open SharpPath GlobalChart OriginalNets RegularMargin RegularSectionDifferential
open MainAssemblyDecember OriginalMomentAssembly IncSurf SurfaceAssembly GaussVolume

open FullParentCore

def FixedFrameBound (k : ℕ) (p : ℝ) : Prop :=
  ∀ e : ℕ, 1 ≤ e → ∃ (C : ℝ) (A B : ℕ), 0 < C ∧
    ∀ (P : ℝ) (d : Fin 3 → ℝ) (Λ : ℝ), 2 ≤ P → (∀ i, 0 < d i) → (∀ i, d i ≤ 1) → 0 ≤ Λ →
    ∀ {κ : Type} [Fintype κ] (c : κ → PhysicalSpace) (L : κ → PositiveFrame),
      (∀ j, OriginalShape d (L j)) → UnitPacking c L Λ →
    ∀ sub : CoefficientSpace k → κ → Prop,
      (∀ F j, sub F j → AugmentedTranslationStopped (P^e)
        (affineCoefficientMap k (c j) (L j).val F, c j, (L j).val)) →
      Estimate (fun j => |(L j).val.det|) sub univ p
        (C*P^A*Λ^(p-1)*(1+Real.log P+Real.log (d 0)⁻¹)^B)

theorem RawIncidence.fixed_frame {k : ℕ} {p : ℝ} (h : RawIncidence k p) :
    FixedFrameBound k p := by
  intro e he
  obtain ⟨C,A,B,hC,run⟩ := h e he
  have hG := gridFactor_pos
  refine ⟨C*gridFactor^(p-1),A,B,by positivity,?_⟩
  intro P d Λ hP hd hu hΛ α _ c L hs hb sub hsub
  have H := run P d _ hP hd hu (mul_nonneg hG.le hΛ) c L hs (hb.extend hΛ) sub hsub
  rw [Real.mul_rpow hG.le hΛ] at H
  convert H using 1
  ring

theorem proposition_7_1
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
    : FixedFrameBound k p ∧
      ∃ U V : ℝ, 0 ≤ U ∧ 0 ≤ V ∧
        (∀ {Ap Bp Cnet : ℝ} (D : Family k p Ap Bp Cnet), UniformPhysical D U V) ∧
        (∀ {Cnet : ℝ} (D : Family k p U V Cnet), assignedEvents D ∧ incidence D) := by
  obtain ⟨fixed,physical⟩ := coefficient_incidence_verified hIFT hCauchy cg hermite
    hBez hDD hCAD hCell hCover hHardt hPlain hPath hQE hQuant hNash hPiece hMono
    hChoice hPuiseux k hk hp hp'
  exact ⟨fixed.raw.fixed_frame,physical⟩

#print axioms proposition_7_1
end PaperI.Incidence
