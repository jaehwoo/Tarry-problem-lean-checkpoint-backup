import AnnularWeighted

/-! Paper II, II714. The coefficient annuli include both endpoints.
At a dyadic tie the countable union estimate requires no disjointness. -/
open PaperI PaperII.AdaptiveTail MeasureTheory Filter
noncomputable section
namespace PaperII.CubicSum

theorem coefficient_cover (A : ℝ) (hA : 0 < A) :
    Metric.closedBall (0 : Phase) A ∪
      (⋃ n : ℕ, coefficientAnnulus 3 (A * (2:ℝ)^n)) = Set.univ := by
  refine Set.eq_univ_of_forall fun P => ?_
  by_cases h : coefficientEuclideanNorm P ≤ A
  · exact Or.inl (by rw [Metric.mem_closedBall,dist_zero_right]
                     exact (coefficient_pi_norm_le_euclidean P).trans h)
  obtain ⟨n,hl,hu⟩ := exists_nat_pow_near ((one_le_div hA).2 (lt_of_not_ge h).le)
    (by norm_num : (1:ℝ) < 2)
  refine Or.inr (Set.mem_iUnion.mpr ⟨n,?_,?_⟩)
  · rw [mul_comm A]
    exact (le_div_iff₀ hA).mp hl
  · exact ((div_lt_iff₀ hA).mp hu).le.trans_eq (by rw [pow_succ];ring)

theorem global_of_annular (a : Amplitude) (p M : ℝ) (hp : 18 < p) (hM : 0 < M)
    (hb : ∀ᶠ R : ℝ in atTop, eLpNorm (fun P : Phase => amplitudeIntegral a.val P)
      (ENNReal.ofReal p) (shell R) ≤ ENNReal.ofReal (M * R^(-(alpha p/2)))) :
    MemLp (fun P : Phase => amplitudeIntegral a.val P) (ENNReal.ofReal p) (coefficientMeasure 3) ∧
    Integrable (fun P : Phase => ‖amplitudeIntegral a.val P‖^p) (coefficientMeasure 3) := by
  obtain ⟨A,hA'⟩ := eventually_atTop.1 (hb.and (eventually_ge_atTop 1))
  have hA : 0 < A := zero_lt_one.trans_le (hA' A le_rfl).2
  let F : Phase → ℂ := amplitudeIntegral a.val
  let f := fun P : Phase => ‖F P‖^p
  let R := fun n : ℕ => A * (2:ℝ)^n
  let s := fun n : ℕ => coefficientAnnulus 3 (R n)
  let μ := coefficientMeasure 3
  have hp' : 0 < p := by linarith
  have hq : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp'
  have hF : Continuous F := continuous_amplitudeIntegral a.val a.property
  have hf : Continuous f := hF.norm.rpow_const (fun _ => Or.inr hp'.le)
  have hball : IntegrableOn f (Metric.closedBall (0 : Phase) A) μ := by
    change IntegrableOn f _ volume
    exact hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hr (n : ℕ) : A ≤ R n :=
    le_mul_of_one_le_right hA.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  have hmem (n : ℕ) : MemLp F (ENNReal.ofReal p) (shell (R n)) :=
    ⟨hF.aestronglyMeasurable,(hA' (R n) (hr n)).1.trans_lt ENNReal.ofReal_lt_top⟩
  have hi (n : ℕ) : IntegrableOn f (s n) μ := by
    have hh := (integrable_norm_rpow_iff (hmem n).1 hq ENNReal.ofReal_ne_top).mpr (hmem n)
    rw [ENNReal.toReal_ofReal hp'.le] at hh
    exact hh
  let t := -(alpha p/2)
  have ht : t < 0 := by
    have hx : 0 < alpha p := by unfold alpha; exact div_pos (by linarith) (by positivity)
    unfold t
    linarith
  have hmom (n : ℕ) : (∫ P in s n, ‖f P‖ ∂μ) ≤ (M*A^t)^p * (((2:ℝ)^(t*p))^n) := by
    have hR := hA.trans_le (hr n)
    have hn : eLpNorm F (ENNReal.ofReal p) (shell (R n)) ≤ ENNReal.ofReal (M*(R n)^t) :=
      (hA' (R n) (hr n)).1
    rw [(hmem n).eLpNorm_eq_integral_rpow_norm hq ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp'.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hn
    have hnp : 0 ≤ ∫ P in s n, f P ∂μ :=
      integral_nonneg (fun P => Real.rpow_nonneg (norm_nonneg _) _)
    have he : (∫ P in s n, ‖f P‖ ∂μ) = ∫ P in s n, f P ∂μ := by
      simp only [f,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rw [he]
    calc
      _ = ((∫ P in s n, f P ∂μ)^p⁻¹)^p := (Real.rpow_inv_rpow hnp hp'.ne').symm
      _ ≤ (M * (R n)^t)^p := Real.rpow_le_rpow (Real.rpow_nonneg hnp _) hn hp'.le
      _ = _ := by
        unfold R
        rw [Real.mul_rpow hA.le (by positivity),← mul_assoc,
          Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul (by positivity : (0:ℝ) ≤ 2^n),
          ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm (n:ℝ),
          Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  have hsum : Summable (fun n => ∫ P in s n, ‖f P‖ ∂μ) := by
    have hh := summable_geometric_of_lt_one
      (by positivity : 0 ≤ (2:ℝ)^(t*p))
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (mul_neg_of_neg_of_pos ht hp'))
    exact Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      hmom (hh.mul_left ((M*A^t)^p))
  have hall := hball.union (integrableOn_iUnion_of_summable_integral_norm hi hsum)
  change IntegrableOn f (Metric.closedBall (0 : Phase) A ∪
    (⋃ n : ℕ, coefficientAnnulus 3 (A*(2:ℝ)^n))) μ at hall
  rw [coefficient_cover A hA,integrableOn_univ] at hall
  refine ⟨(integrable_norm_rpow_iff (hF.aestronglyMeasurable (μ := μ)) hq
    ENNReal.ofReal_ne_top).mp ?_,hall⟩
  rw [ENNReal.toReal_ofReal hp'.le]
  exact hall

#print axioms coefficient_cover
#print axioms global_of_annular
end PaperII.CubicSum
