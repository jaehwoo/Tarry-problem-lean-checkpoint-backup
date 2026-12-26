import MeshTwo
import MeshMass

/-! II703–714. One β is chosen after both shape-independent exponents
and before the amplitude. The two weighted estimates are supplied on
precisely the resolution selected by the tail argument. -/
noncomputable section
open PaperI PaperII.Adaptive PaperII.AdaptiveTail PaperII.DifferentialWeight
open PaperII.Regular PaperII.CubicLocalComparison MeasureTheory
open scoped Classical
namespace PaperII.CubicSum
variable {θ l u : ℝ} {X : Set PhysicalSpace}

open Filter PaperII.CubicThresholds

theorem cubic_annular (hQE : PublishedRealSemialgebraicity) (hLoj : PublishedCompactLojasiewicz)
    (U X : Set PhysicalSpace) (hU : Bornology.IsBounded U)
    (hX : Bornology.IsBounded X)
    (he : ∀ x ∈ U, ∀ y, physicalEuclideanNorm (y-x) ≤ 1 → y ∈ X)
    (CX C₀ : ℝ) (hx : 2 ≤ CX) (hc : 2 ≤ C₀)
    (b c₁ : ℝ) (hb : 0 < b) (hb' : b ≤ radiusCap)
    (hc₁ : 0 < c₁) (hc₁' : c₁ ≤ coreRatio)
    (p : ℝ) (hp : 18 < p) :
    ∃ (β : ℝ) (N : ℕ) (A : ℕ) (M : Amplitude → ℝ),
      0 < β ∧ β < 2/3 ∧ 0 < A ∧ β*((scaleK A p+28)/p) < alpha p/4 ∧
      19/p + alpha p/2 < β*N/12 ∧ (∀ a, 0 < M a) ∧
      ∀ᶠ R : ℝ in atTop, ∀ a : Amplitude, tsupport a.val ⊆ U →
        eLpNorm (fun P : Phase => amplitudeIntegral a.val P) (ENNReal.ofReal p) (shell R) ≤
          ENNReal.ofReal (M a * R^(-(alpha p/2))) := by
  obtain ⟨K₀,_,A,hAn,hI⟩ := two_regimes hQE hLoj X hX CX C₀ hx hc b c₁ hb hb' hc₁ hc₁'
  choose I hI₀ hIb using hI p (by linarith)
  obtain ⟨β,N,O,Z₀,D,C,hβ,hβ',hA,hN,hO,hZ₀,hD,hg⟩ :=
    annular_of_incidence U X hU hX he CX C₀ hx hc b c₁ hb hb' hc₁ hc₁' p
      (scaleK A p) (scaleLog A p) hp
  let M := fun a => D a + Z₀ * (I a * (64:ℝ)^p * massLoss O C₀ c₁ p a.val)^(1/p)
  refine ⟨β,N,A,M,hβ,hβ',hAn,hA,hN,?_,?_⟩
  · intro a
    have ht := massLoss_nonneg hO.le hc hc₁ p a.val
    have hi := hI₀ a
    exact add_pos_of_pos_of_nonneg (hD a) (mul_nonneg hZ₀.le (Real.rpow_nonneg (by positivity) _))
  filter_upwards [hg,eventually_ge_atTop 2,
    (tendsto_rpow_atTop hβ).eventually (eventually_ge_atTop K₀)] with R h hR hk
  intro a ha
  obtain ⟨hL,g,_,hga⟩ := h
  obtain ⟨hres,hfinal⟩ := hga a ha
  exact hfinal (I a) (hI₀ a) fun above d _ =>
    hIb a R (R^β) hR hk hL g U C hres above d

#print axioms cubic_annular
