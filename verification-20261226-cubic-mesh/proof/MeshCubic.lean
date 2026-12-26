import MeshGlobal
import MeshSmooth

/-! II703–714. The global smooth-amplitude conclusion, including the
bounded coefficient region. No quantitative seminorm conclusion is made. -/
open PaperI PaperII.CubicThresholds MeasureTheory
noncomputable section
namespace PaperII.CubicSum

theorem cubic_smooth (hQE : PublishedRealSemialgebraicity) (hLoj : PublishedCompactLojasiewicz)
    (a : PhysicalSpace → ℂ) (ha : SmoothCompactAmplitude a) (p : ℝ) (hp : 18 < p) :
    MemLp (fun P : CoefficientSpace 3 => amplitudeIntegral a P)
      (ENNReal.ofReal p) (coefficientMeasure 3) ∧
    Integrable (fun P : CoefficientSpace 3 => ‖amplitudeIntegral a P‖^p)
      (coefficientMeasure 3) := by
  obtain ⟨M,hM,h⟩ := smooth_annular hQE hLoj a ha p hp
  exact global_of_annular ⟨a,ha⟩ p M hp hM h

#print axioms cubic_smooth
