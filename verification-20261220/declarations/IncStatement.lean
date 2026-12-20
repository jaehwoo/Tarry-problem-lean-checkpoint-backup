import IncUnified
import IncSurfCharts

/-! I3001–3014. The two earlier assignment estimates must be for one
roster. The input is geometric, on the strict small-fifth branch only.
There are no restrictions on how a smaller selection is made. -/
noncomputable section
open Set MeasureTheory RegularIntervalPreparation
open scoped Classical
namespace PaperI.Incidence
open SharpPath GlobalChart OriginalNets RegularMargin RegularSectionDifferential
open MainAssemblyDecember OriginalMomentAssembly IncSurf
variable {k l : ℕ} {d : ℝ} {κ : Type}

def ChartInput (a t : ℕ) (P Λ : ℝ) (q : κ → Alphabet d l) (g : κ → Gp)
    (sel : CoefficientSpace k → κ → Prop) (U : Set (CoefficientSpace k)) : Prop :=
  ∃ X : Charts k κ (Alphabet d l) (P^t*(1+Real.log P+Real.log d⁻¹)^t) (P^t*Λ),
    X.tail q g (P^t) ∧
    ∀ F ∈ U, ∀ j, sel F j → augmentedOrbitSingularValues k (stateAt q g F j) 4 < (P^a)⁻¹ →
      ∃ s, X.assign (q j) (FollowLabel.diagonalState (diagonal d l (q j)) F).1 j s

theorem ChartInput.surface [Fintype κ] {a t : ℕ} {P Λ : ℝ} {q : κ → Alphabet d l}
    {g : κ → Gp} {sel : CoefficientSpace k → κ → Prop} {U : Set (CoefficientSpace k)}
    (hx : ChartInput a t P Λ q g sel U) : SurfaceInput a t P Λ q g sel U := by
  obtain ⟨X,ht,hcov⟩ := hx
  exact ⟨X.roster,X.fixed q g ht,fun F hF j hj h => (X.cover _ _ _).mpr (hcov F hF j hj h)⟩

/-- Parts (i) and (iii) from the common assignments and their upstream
bounds. Taking sub = sel and U = univ gives the full-space estimate.
The constant and both powers are fixed before the chosen family. -/
theorem coefficient_incidence (cg : SharpDescent.PublishedComplexClebschGordan)
    (hermite : BalancedHermite.PublishedHermiteUniqueness)
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (k a t γ l : ℕ) (hk : 14 ≤ k) (ha : 1 ≤ a) {p : ℝ}
    (hp : (chi k : ℝ)+3 < p) (hp' : p < (chi k : ℝ)+3+1/16) :
    ∃ (C : ℝ) (A B : ℕ), 0 < C ∧
    ∀ P d Λ : ℝ, 2 ≤ P → 0 < d → d ≤ 1 → 0 ≤ Λ →
    ∀ {κ : Type} [Fintype κ] (q : κ → Alphabet d l) (g : κ → Gp) (vol : κ → ℝ),
     (∀ j, 0 < vol j) → (∀ j, vol j ≤ 8 * |(Matrix.diagonal (diagonal d l (q j))).det|) →
     BinPacking q g Finset.univ Λ γ →
    ∀ (sel : CoefficientSpace k → κ → Prop) (U : Set (CoefficientSpace k)), MeasurableSet U →
      (∀ F ∈ U, ∀ j, sel F j → AugmentedTranslationStopped (P^a) (stateAt q g F j)) →
      ChartInput a t P Λ q g sel U →
      ∀ sub : CoefficientSpace k → κ → Prop, (∀ F ∈ U, ∀ j, sub F j → sel F j) →
        Estimate vol sub U p (C*P^A*Λ^(p-1)*(1+Real.log P+Real.log d⁻¹)^B) := by
  obtain ⟨C,A,B,hC,h⟩ := unified_events cg hermite hCAD hCell hQE k a t γ l hk ha hp hp'
  obtain ⟨D,hD,moment⟩ := uniform_estimate hk hp hp'
  refine ⟨D*C,A,B,mul_pos hD hC,?_⟩
  intro P d Λ hP hd hd1 hΛ α _ q g vol hv hr hpack sel U hU hs hx sub hsub
  obtain ⟨E⟩ := h P d Λ hP hd hd1 hΛ q g vol hv hr hpack sub U
    (fun F hF j hj => hs F hF j (hsub F hF j hj)) (hx.surface.restrict hsub)
  rw [mul_assoc D C,mul_assoc D,mul_assoc D]
  exact moment hv hU E

#print axioms ChartInput.surface
#print axioms coefficient_incidence
end PaperI.Incidence
