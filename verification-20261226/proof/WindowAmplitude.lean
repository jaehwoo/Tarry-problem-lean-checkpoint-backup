import SignedSheets
import PaperILean.CommonNullActualParabolicRoster

/-! Transfer the actual coefficient and horizontal curvature estimates to
the two scalar windows. The horizontal derivative in the ribbon input is
one-dimensional, so the first derivative must agree on a neighborhood. -/
noncomputable section
namespace PaperI.Incidence
open Set Filter BoundedCharacteristic CollarH3 CommonNullAssignment Preparation
open PaperII.QuarticConnection (graphY graphYY tangentFrame)
open scoped ContDiff Topology

theorem window_second {E : Set Plane} {c : Plane → ℝ} {p : Plane}
    (ho : IsOpen E) (hc : ContDiffOn ℝ ∞ c E) (hp : p ∈ E) :
    derivX (derivX c) p = graphYY c p := by
  have hY : ContDiffAt ℝ ∞ (graphY c) p :=
    ((hc.contDiffAt (ho.mem_nhds hp)).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  have hq : ContinuousAt (fun y : ℝ => (y,p.2)) p.1 :=
    (continuous_id.prodMk continuous_const).continuousAt
  have he : (fun y => derivX c (y,p.2)) =ᶠ[𝓝 p.1] fun y => graphY c (y,p.2) := by
    filter_upwards [hq (ho.mem_nhds (show (p.1,p.2) ∈ E from hp))] with y hy
    exact physical_horizontal_readout ((hc.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp))
  exact he.deriv_eq.trans (physical_horizontal_readout (hY.differentiableAt (by simp)))

theorem sheet_amplitude {k m a : ℕ} {F : CoefficientSpace k}
    {E : Set Plane} {c d : Plane → ℝ} {P : ℝ}
    (h : NullSheetData m F E c d P a a) :
    (∀ q ∈ E, coefficientEuclideanNorm
      (originalUpperCoefficientPullback F (tangentFrame c d q)) ≤ P^a) ∧
    ∀ q ∈ E, |derivX (derivX c) q| ≤ P^a := by
  refine ⟨h.coeff,?_⟩
  intro q hq
  rw [window_second h.openE h.smooth hq]
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans (h.curvature_upper q hq)

#print axioms sheet_amplitude
end PaperI.Incidence
