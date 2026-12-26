import CubicSumGroups

/-! Paper II II668–698, for either of the groups entering the tail equality.
The analytic input still needed is the integrable estimate at II683. -/
noncomputable section
open PaperI PaperII.Adaptive PaperII.AdaptiveTail PaperII.CubicLocalComparison MeasureTheory
namespace PaperII.CubicSum

theorem small_linear (p : ℝ) (hp : 18 < p)
    (X : Set PhysicalSpace) (hX : Bornology.IsBounded X)
    (CX C₀ : ℝ) (hx : 2 ≤ CX) (hc : 2 ≤ C₀) :
    ∃ B K₀ : ℝ, 0 < B ∧ 1 ≤ K₀ ∧
    ∀ (R β H : ℝ), 2 ≤ R → 0 < β → β < (2:ℝ)/3 → 0 ≤ H →
    let K := R^β
    let L := cubicRegularization CX C₀ R K
    K₀ ≤ K → ∀ (hL : 0 < L) (θ l u b : ℝ) (g : Grid θ l u X), θ ≤ 1 →
    ∀ (U : Set PhysicalSpace) (a : PhysicalSpace → ℂ) (C : ℕ → ℝ),
    Resolution g U a C R L hL (cubicThreshold K) b →
    ∀ above : Bool,
    let G := grouped g U a L hL K b above
    (∀ d ∈ coarseDyadicShapes g.L g.hL,
      IntegrableOn (fun P => ‖G d P‖^p) (coefficientAnnulus 3 R) (coefficientMeasure 3) ∧
      moment p R (G d) ≤ H * W p d) →
    ∑ d ∈ coarseDyadicShapes g.L g.hL, moment p R (G d) ^ (1/p) ≤
      B * H^(1/p) * R^(-(p-18)/(3*p)) := by
  obtain ⟨B,hB,hbound⟩ := small_linear_of_moments p hp X hX ((9*2)^3*20) (by norm_num)
  obtain ⟨K₀,hK₀,ht⟩ := uniform_total X hX CX C₀ hx hc
  refine ⟨B,K₀,hB,hK₀,?_⟩
  intro R β H hR _ hβ hH K L hK hL θ l u b g hθ U a C hres above G hm
  refine hbound g.L R β H g.hL (by linarith) hβ.le hH G ?_ hm
  intro d _ P hP hg
  exact grouped_active g U a L hL K b R (hK₀.trans hK) hθ C hres P hP.2
    (fun x h => ht R K hR hK P hP.2 x h _ (minimizingFrame_is_minimum P x L hL))
    above d hg

#print axioms small_linear
end PaperII.CubicSum
