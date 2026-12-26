import ProjectionBox

/-! Unconditional finiteness in II507. The ambient volume argument keeps
the density loss. It therefore does not establish the uniform bound II511. -/
noncomputable section
namespace PaperII.Regular
open PaperI MeasureTheory

theorem bounded_pose_mass (E : Sides) {R : ℝ} (hR : 1 ≤ R) :
    mu E (Metric.closedBall (0 : Vec) (10*R) ×ˢ Set.univ) =
      ENNReal.ofReal (density E * (20*R)^3) := by
  haveI := rotationHaarMeasure_isProbabilityMeasure
  rw [mu, Measure.smul_apply, smul_eq_mul, Measure.prod_prod, measure_univ, mul_one,
    Real.volume_pi_closedBall _ (by linarith : 0 ≤ 10*R), ENNReal.ofReal_mul (density_pos E).le]
  rw [show 2 * (10*R) = 20*R by ring, Fintype.card_fin]

/-- Any separated set as in II507 is finite, even before the regularity
assumptions. This weaker bound has an explicit loss of the normalized density. -/
theorem ambient_packing (R : ℝ) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : Sides), (∀ i, E.e i ≤ R) →
    ∀ (S : Set Pose) (a : ℝ), 0 < a → a ≤ 1 →
    (∀ p ∈ S, ‖p.1‖ ≤ R) →
    (∀ p ∈ S, ∀ q ∈ S, p ≠ q → a ≤ ‖rel (frame E p) (frame E q)‖) →
    S.Finite ∧ (S.ncard : ℝ) ≤ C * density E / a^6 := by
  obtain ⟨b,hb,hm⟩ := window_mass (ι := Pose)
  have hr : 0 < R := by linarith
  refine ⟨(20*R)^3*12^6/b, by positivity, fun E he S a ha ha' centers sep => ?_⟩
  have hs : 0 < a/12 := by positivity
  apply finite_count_of_subfamilies
  intro T hT
  have hl := hm E id T a (a/12) hs (by linarith) (by linarith)
    (fun p hp q hq => sep p (hT hp) q (hT hq))
  have hi : mu E (⋃ p ∈ T, window E p (a/12)) ≤
      ENNReal.ofReal (density E * (20*R)^3) := by
    rw [← bounded_pose_mass E hR]
    apply measure_mono
    intro q hq
    obtain ⟨p,hp,hpq⟩ := Set.mem_iUnion₂.mp hq
    refine ⟨Metric.mem_closedBall.mpr ?_, Set.mem_univ _⟩
    rw [dist_zero_right]
    exact window_center_bound E p q hR he (centers p (hT hp)) hs (by linarith) hpq
  have hd := density_pos E
  have h := hl.trans (ENNReal.toReal_le_of_le_ofReal (by positivity) hi)
  refine ((le_div_iff₀ (by positivity : 0 < b * (a/12)^6)).mpr h).trans_eq ?_
  field_simp
  ring

#print axioms bounded_pose_mass
#print axioms ambient_packing
