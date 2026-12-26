import LowQuadratic
import CubicMoment
import PaperILean.NecessityAssembly

/-! II86–94 and II5188 in degrees two and three. The lower direction uses
Paper I for every positive exponent up to and including the threshold.
The hypotheses on the upper direction are kept separate by degree. -/

open PaperI MeasureTheory
open PaperII.QuadraticUpper PaperII.CubicThresholds
namespace PaperII.LowDegrees

def Conclusion (k : ℕ) (p : ℝ) : Prop :=
  (MemLp (cubeIntegral : CoefficientSpace k → ℂ) (ENNReal.ofReal p) (coefficientMeasure k) ↔
    (chi k : ℝ) + 3 < p) ∧
  ((chi k : ℝ) + 3 < p → SmoothUniformBound k p ∧
    ∀ a : PhysicalSpace → ℂ, SmoothCompactAmplitude a →
      MemLp (amplitudeIntegral a : CoefficientSpace k → ℂ) (ENNReal.ofReal p) (coefficientMeasure k))

theorem conclusion_of_upper (hDLMF : NecessityAnalyticDLMF.PublishedDLMFMonomial)
    (k : ℕ) (hk2 : 2 ≤ k) (p : ℝ) (hp : 0 < p)
    (upper : (chi k : ℝ) + 3 < p →
      MemLp (cubeIntegral : CoefficientSpace k → ℂ) (ENNReal.ofReal p) (coefficientMeasure k) ∧
      SmoothUniformBound k p ∧
      ∀ a : PhysicalSpace → ℂ, SmoothCompactAmplitude a →
        MemLp (amplitudeIntegral a : CoefficientSpace k → ℂ)
          (ENNReal.ofReal p) (coefficientMeasure k)) : Conclusion k p := by
  refine ⟨⟨?_, fun h => (upper h).1⟩, fun h => (upper h).2⟩
  intro hcube
  exact lt_of_not_ge fun hle =>
    NecessityAssembly.necessity_assembly_stage hDLMF k hk2 p hp hle hcube

theorem two (hPublished : PublishedMockenhauptQuadraticCube)
    (hDLMF : NecessityAnalyticDLMF.PublishedDLMFMonomial)
    (p : ℝ) (hp : 0 < p) : Conclusion 2 p := by
  apply conclusion_of_upper hDLMF 2 le_rfl p hp
  intro h
  have hchi : (chi 2 : ℝ) + 3 = 8 := by
    norm_num [chi, show Nat.choose 5 4 = 5 by decide]
  rw [hchi] at h
  obtain ⟨⟨ha,hu⟩,hc⟩ := quadratic_upper_bound hPublished p h
  exact ⟨hc,hu,ha⟩

theorem three (hQE : PublishedRealSemialgebraicity) (hLoj : PublishedCompactLojasiewicz)
    (hDLMF : NecessityAnalyticDLMF.PublishedDLMFMonomial)
    (p : ℝ) (hp : 0 < p) : Conclusion 3 p := by
  apply conclusion_of_upper hDLMF 3 (by decide) p hp
  intro h
  have hchi : (chi 3 : ℝ) + 3 = 18 := by
    norm_num [chi, show Nat.choose 6 4 = 15 by decide]
  rw [hchi] at h
  obtain ⟨hu,ha,_,hc,_⟩ := CubicSum.cubic_theorem hQE hLoj p h
  exact ⟨hc,hu,fun a hsa => (ha a hsa).1⟩

theorem two_three (hPublished : PublishedMockenhauptQuadraticCube)
    (hQE : PublishedRealSemialgebraicity) (hLoj : PublishedCompactLojasiewicz)
    (hDLMF : NecessityAnalyticDLMF.PublishedDLMFMonomial)
    (k : ℕ) (hk2 : 2 ≤ k) (hk3 : k ≤ 3) (p : ℝ) (hp : 0 < p) : Conclusion k p := by
  rcases (show k = 2 ∨ k = 3 by omega) with rfl | rfl
  · exact two hPublished hDLMF p hp
  · exact three hQE hLoj hDLMF p hp

#print axioms conclusion_of_upper
#print axioms two
#print axioms three
#print axioms two_three
end PaperII.LowDegrees
