import MeshCubic
import PaperILean.CubeLpReduction

/-! II716. Specialize Paper I's dyadic tensor decomposition and coefficient change
of variables to d = k = 3. The geometric series uses p > 15. -/
open PaperI PaperII.CubicThresholds MeasureTheory
noncomputable section
namespace PaperII.CubicSum

theorem cubic_cube (hQE : PublishedRealSemialgebraicity) (hLoj : PublishedCompactLojasiewicz)
    (p : ℝ) (hp : 18 < p) :
    MemLp (fun P : CoefficientSpace 3 => cubeIntegral P)
      (ENNReal.ofReal p) (coefficientMeasure 3) ∧
    Integrable (fun P : CoefficientSpace 3 => ‖cubeIntegral P‖^p)
      (coefficientMeasure 3) := by
  have hχ : chi 3 = 15 := by decide
  have hm := AllDim.cubeIntegral_memLp_of_smooth_three 3 (by norm_num) p (by linarith)
    (fun a ha => (cubic_smooth hQE hLoj a ha p hp).1)
    (by rw [hχ]; norm_num; linarith)
  have hpos : 0 < p := by linarith
  have hi := (integrable_norm_rpow_iff hm.1
    (ENNReal.ofReal_ne_zero_iff.mpr hpos) ENNReal.ofReal_ne_top).mpr hm
  rw [ENNReal.toReal_ofReal hpos.le] at hi
  exact ⟨hm,hi⟩

#print axioms cubic_cube
end PaperII.CubicSum
