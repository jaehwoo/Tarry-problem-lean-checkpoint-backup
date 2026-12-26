import UnitCubic
import CubicCube
import PaperILean.AmplitudeClassGlobalBounds
import PaperILean.HomogeneousClassBound

/-! II716. The global estimate in the project's original seminorm,
with the order and constant chosen for the whole compact support class. -/
open PaperI PaperII.AdaptiveTail PaperII.CubicThresholds MeasureTheory Filter
noncomputable section
namespace PaperII.CubicSum

theorem cubic_uniform (hQE : PublishedRealSemialgebraicity) (hLoj : PublishedCompactLojasiewicz)
    (p : ℝ) (hp : 18 < p) : SmoothUniformBound 3 p := by
  apply (smoothUniformBound_iff_unit_class_bounds 3 p).mpr
  intro K hK
  obtain ⟨N,M,hM,h⟩ := unit_cubic hQE hLoj K hK p hp
  obtain ⟨R,hR⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop 1))
  have hr : 0 < R := zero_lt_one.trans_le (hR R le_rfl).2
  have hp' : 0 < p := by linarith
  have hs : 0 < alpha p/2 :=
    div_pos (div_pos (by linarith) (by positivity)) (by norm_num)
  have hc := amplitudeClassGlobalPowerConstant_nonneg 3 p R M (alpha p/2) 1 K hp' hr hM.le hs
    zero_le_one
  refine ⟨N, (amplitudeClassGlobalPowerConstant 3 p R M (alpha p/2) 1 K)^(1/p),
    Real.rpow_nonneg hc _,?_⟩
  intro a ha hu hn
  have ha₁ := norm_le_of_smoothSeminorm_le N a 1 zero_le_one
    (by rw [ENNReal.ofReal_one]; exact hn)
  exact (amplitudeIntegral_class_global_bound 3 p R M (alpha p/2) 1 K hK hp' hr hM.le hs
    zero_le_one a ha hu ha₁ fun T ht => (hR T ht).1 ⟨a,ha⟩ hu hn).1

#print axioms cubic_uniform
end PaperII.CubicSum
