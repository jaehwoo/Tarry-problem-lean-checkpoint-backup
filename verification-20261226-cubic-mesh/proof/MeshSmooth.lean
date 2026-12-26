import MeshAnnular
/-! II703–714. Eliminate the auxiliary bounded sets and scale parameters
by a fixed enlargement of the support. -/
noncomputable section
open PaperI PaperII.Adaptive PaperII.AdaptiveTail PaperII.DifferentialWeight
open PaperII.Regular PaperII.CubicLocalComparison MeasureTheory
open scoped Classical
namespace PaperII.CubicSum
variable {θ l u : ℝ} {X : Set PhysicalSpace}

open Filter PaperII.CubicThresholds

theorem smooth_annular (hQE : PublishedRealSemialgebraicity) (hLoj : PublishedCompactLojasiewicz)
    (a : PhysicalSpace → ℂ) (ha : SmoothCompactAmplitude a) (p : ℝ) (hp : 18 < p) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ R : ℝ in atTop,
      eLpNorm (fun P : Phase => amplitudeIntegral a P) (ENNReal.ofReal p) (shell R) ≤
        ENNReal.ofReal (M * R^(-(alpha p/2))) := by
  let U := tsupport a
  have hU : Bornology.IsBounded U := (show IsCompact (tsupport a) from ha.2).isBounded
  obtain ⟨C,hC⟩ := hU.exists_norm_le
  let X := Metric.closedBall (0 : PhysicalSpace) (C+1)
  have he (x) (hx : x ∈ U) (y) (hy : physicalEuclideanNorm (y-x) ≤ 1) : y ∈ X := by
    rw [show X = Metric.closedBall (0 : PhysicalSpace) (C+1) from rfl,
      Metric.mem_closedBall,dist_zero_right]
    exact (show ‖y‖ ≤ ‖x‖ + ‖y-x‖ by simpa using norm_add_le x (y-x)).trans
      (add_le_add (hC x hx) ((physical_pi_norm_le _).trans hy))
  obtain ⟨_,_,_,M,_,_,_,_,_,hm,h⟩ := cubic_annular hQE hLoj U X hU
    Metric.isBounded_closedBall he 2 2 le_rfl le_rfl radiusCap coreRatio
    (by norm_num [radiusCap]) le_rfl (by norm_num [coreRatio]) le_rfl p hp
  let a' : Amplitude := ⟨a,ha⟩
  exact ⟨M a',hm a',h.mono fun _ hx => hx a' Set.Subset.rfl⟩

#print axioms smooth_annular
