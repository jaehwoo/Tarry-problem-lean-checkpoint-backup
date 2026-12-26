import AnnularReduction
import CubicSumBorel

/-! II610, II639 to II703–714. Both weighted inputs refer to the exact
coarse shape and actual adaptive membership. -/
open PaperII.DifferentialWeight
open PaperI PaperII.Adaptive PaperII.AdaptiveTail PaperII.CubicLocalComparison
open MeasureTheory Filter
open scoped Classical
noncomputable section
namespace PaperII.CubicSum

theorem annular_of_weighted_bounds (U X : Set PhysicalSpace) (hU : Bornology.IsBounded U)
    (hX : Bornology.IsBounded X)
    (he : ∀ x ∈ U, ∀ y, physicalEuclideanNorm (y-x) ≤ 1 → y ∈ X)
    (CX C₀ : ℝ) (hx : 2 ≤ CX) (hc : 2 ≤ C₀)
    (b c₁ : ℝ) (hb : 0 < b) (hb' : b ≤ radiusCap)
    (hc₁ : 0 < c₁) (hc₁' : c₁ ≤ coreRatio)
    (p A B : ℝ) (hp : 18 < p) :
    ∃ (β : ℝ) (N : ℕ) (Z₀ : ℝ) (D : Amplitude → ℝ) (C : ℕ → ℝ),
    0 < β ∧ β < 2/3 ∧ β*A < alpha p/4 ∧ 19/p + alpha p/2 < β*N/12 ∧
    0 < Z₀ ∧ (∀ a, 0 < D a) ∧
    ∀ᶠ R : ℝ in atTop,
    let K := R^β
    let L := cubicRegularization CX C₀ R K
    let η := cubicThreshold K
    ∃ (hL : 0 < L) (g : Grid (precision c₁ L K) (bottom b L) (topRadius b L η) X),
    ∀ a : Amplitude, tsupport a.val ⊆ U →
      Resolution g U a.val C R L hL η b ∧
      ∀ I J Z : ℝ, 0 ≤ I → 0 ≤ J → 0 ≤ Z →
      (I * (64:ℝ)^p * J)^(1/p) ≤ Z * K^A * Real.log (CX*R)^B →
      (∀ above : Bool, ∀ d ∈ coarseDyadicShapes g.L g.hL,
        let F := g.family.filter (fun i => i.2.1.val = d)
        let M := incidence g U a.val L hL K b above d
        Integrable (fun P => M P ^ p) (shell R) ∧
        (∫ P, M P ^ p ∂shell R) ≤ I * PaperII.DifferentialWeight.Z F (g.label bump) a.val 1 ∧
        resource g a.val p d ≤ J * W p d) →
      eLpNorm (fun P : Phase => amplitudeIntegral a.val P) (ENNReal.ofReal p) (shell R) ≤
        ENNReal.ofReal ((D a + Z₀ * Z) * R^(-(alpha p/2))) := by
  obtain ⟨β,N,Z₀,D,C,hβ,hβ',hA,hN,hZ₀,hD,hg⟩ :=
    annular_of_shape_moments U X hU hX he CX C₀ hx hc b c₁ hb hb' hc₁ hc₁' p A B hp
  refine ⟨β,N,Z₀,D,C,hβ,hβ',hA,hN,hZ₀,hD,?_⟩
  filter_upwards [eventually_ge_atTop 2, hg] with R hR hr
  intro K L η
  obtain ⟨hL,g,ha⟩ := hr
  have hk : 1 ≤ K := Real.one_le_rpow (by linarith : 1 ≤ R) hβ.le
  have hθ : precision c₁ L K ≤ 1 := by
    have h := parameter_bounds CX C₀ R K b c₁ hx hc hR hk hb
      (hb'.trans (by norm_num [radiusCap])) hc₁
    exact h.2.2.2.2.1.trans (hc₁'.trans (by norm_num [coreRatio]))
  refine ⟨hL,g,?_⟩
  intro a hau
  obtain ⟨hres,ht⟩ := ha a hau
  refine ⟨hres,?_⟩
  intro I J Z hI hJ hZ hscale hw
  refine ht (I * (64:ℝ)^p * J) Z (by positivity) hZ hscale ?_
  intro above d hd
  obtain ⟨hi,hm,hbnd⟩ := hw above d hd
  exact shape_integral g hθ U a.val a.property L hL K b R C hres above d hd p hp I J hI
    (grouped_measurable g U a.val L hL K b R hk C hres above d).aemeasurable hi hm hbnd

#print axioms annular_of_weighted_bounds
end PaperII.CubicSum
