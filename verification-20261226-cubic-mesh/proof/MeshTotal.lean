import MeshTwo
import MeshCombine

/-! Paper II, II641. The same choice of constants works for all shapes. -/
noncomputable section
open PaperI PaperII.Adaptive PaperII.AdaptiveTail PaperII.DifferentialWeight
open PaperII.Regular PaperII.CubicLocalComparison MeasureTheory
open scoped Classical
namespace PaperII.CubicSum
variable {θ l u : ℝ} {X : Set PhysicalSpace}

open PaperII.CubicThresholds

theorem total_regime (hQE : PublishedRealSemialgebraicity) (hLoj : PublishedCompactLojasiewicz)
    (X : Set PhysicalSpace) (hX : Bornology.IsBounded X) (CX C₀ : ℝ) (hx : 2 ≤ CX) (hc : 2 ≤ C₀)
    (b c₁ : ℝ) (hb : 0 < b) (hb' : b ≤ radiusCap) (hc₁ : 0 < c₁) (hc₁' : c₁ ≤ coreRatio) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∃ A : ℕ, 0 < A ∧
    ∀ p : ℝ, 1 ≤ p → ∀ a : Amplitude, ∃ I : ℝ, 0 ≤ I ∧
    ∀ R K : ℝ, 2 ≤ R → K₀ ≤ K →
    let L := cubicRegularization CX C₀ R K
    let η := cubicThreshold K
    ∀ (hL : 0 < L) (g : Grid (precision c₁ L K) (bottom b L) (topRadius b L η) X)
      (U : Set PhysicalSpace) (C : ℕ → ℝ), Resolution g U a.val C R L hL η b →
    ∀ d : Fin 3 → ℝ,
      let M := fun t => incidence g U a.val L hL K b t d
      Integrable (fun P => (M true P + M false P) ^ p) (shell R) ∧
      (∫ P, (M true P + M false P) ^ p ∂shell R) ≤
        (2:ℝ)^p * ((I * K^(scaleK A p) * Real.log (CX*R)^(scaleLog A p)) *
          Z (coarseKeys g d) (g.label bump) a.val 1) := by
  obtain ⟨K₀,hK,A,hA,hm⟩ := two_regimes hQE hLoj X hX CX C₀ hx hc b c₁ hb hb' hc₁ hc₁'
  refine ⟨K₀,hK,A,hA,?_⟩
  intro p hp a
  obtain ⟨I,hi,h⟩ := hm p hp a
  refine ⟨I,hi,?_⟩
  intro R K hr hk L η hL g U C hres d
  exact combined_incidence g U a.val L hL K b R p _ d hp
    (fun t => h R K hr hk hL g U C hres t d)

#print axioms total_regime
