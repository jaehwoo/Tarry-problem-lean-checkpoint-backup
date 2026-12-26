import UnitIncidence
import UnitAnnular
import UnitMass

/-! II703–716. A common lower radius and a common decay constant for
all amplitudes in the finite derivative class on a fixed compact set. -/
noncomputable section
open PaperI PaperII.Adaptive PaperII.AdaptiveTail PaperII.DifferentialWeight
open PaperII.Regular PaperII.CubicLocalComparison MeasureTheory Filter
open PaperII.CubicThresholds
open scoped Classical
namespace PaperII.CubicSum

theorem unit_cubic (hQE : PublishedRealSemialgebraicity) (hLoj : PublishedCompactLojasiewicz)
    (U : Set PhysicalSpace) (hU : IsCompact U) (p : ℝ) (hp : 18 < p) :
    ∃ (N : ℕ) (M : ℝ), 0 < M ∧
    ∀ᶠ R : ℝ in atTop, ∀ a : Amplitude, tsupport a.val ⊆ U → smoothSeminorm N a.val ≤ 1 →
      eLpNorm (fun P : Phase => amplitudeIntegral a.val P) (ENNReal.ofReal p) (shell R) ≤
        ENNReal.ofReal (M * R^(-(alpha p/2))) := by
  obtain ⟨r,hr⟩ := hU.isBounded.exists_norm_le
  let X := Metric.closedBall (0 : PhysicalSpace) (r+1)
  have he (x) (hx : x ∈ U) (y) (hy : physicalEuclideanNorm (y-x) ≤ 1) : y ∈ X := by
    rw [show X = Metric.closedBall (0 : PhysicalSpace) (r+1) from rfl,
      Metric.mem_closedBall,dist_zero_right]
    exact (show ‖y‖ ≤ ‖x‖ + ‖y-x‖ by simpa using norm_add_le x (y-x)).trans
      (add_le_add (hr x hx) ((physical_pi_norm_le _).trans hy))
  have hX : Bornology.IsBounded X := Metric.isBounded_closedBall
  have hb : 0 < radiusCap := by norm_num [radiusCap]
  have hc₁ : 0 < coreRatio := by norm_num [coreRatio]
  obtain ⟨K₀,_,A,_,hI⟩ := unit_incidence hQE hLoj X hX 2 2 le_rfl le_rfl
    radiusCap coreRatio hb le_rfl hc₁ le_rfl
  obtain ⟨I,hi,hIb⟩ := hI p (by linarith)
  obtain ⟨β,N,O,Z₀,D,C,hβ,_,_,_,hO,hZ₀,hD,hg⟩ :=
    unit_annular_of_incidence U X hU.isBounded hX he 2 2 le_rfl le_rfl radiusCap coreRatio
      hb le_rfl hc₁ le_rfl p (scaleK A p) (scaleLog A p) hp
  let B := max 0 (classLoss U O 2 coreRatio p)
  have hB : 0 ≤ B := le_max_left _ _
  let M := D + Z₀ * (I * (64:ℝ)^p * B)^(1/p)
  refine ⟨N,M,by unfold M; positivity,?_⟩
  filter_upwards [hg,eventually_ge_atTop 2,
    (tendsto_rpow_atTop hβ).eventually (eventually_ge_atTop K₀)] with R h hR hk
  intro a hu ha
  rw [← ENNReal.ofReal_one] at ha
  have hs := norm_le_of_smoothSeminorm_le N a.val 1 zero_le_one ha
  have hn := iteratedFDeriv_norm_le_of_smoothSeminorm_le N a.val 1 zero_le_one ha
  obtain ⟨hL,g,_,hga⟩ := h
  obtain ⟨hres,hfinal⟩ := hga a hu hn
  have hl := hfinal I hi fun above d _ =>
    hIb a hs R (R^β) hR hk hL g U C hres above d
  have hm := massLoss_nonneg hO.le le_rfl hc₁ p a.val
  have hle : massLoss O 2 coreRatio p a.val ≤ B :=
    (mass_unit_le U hU hO.le le_rfl hc₁ p a.val hu hs).trans (le_max_right _ _)
  refine hl.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_
    (Real.rpow_nonneg (by linarith) _)))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hle (by positivity))
      (by have : 0 < p := by linarith
          positivity)) hZ₀.le)

#print axioms unit_cubic
end PaperII.CubicSum
