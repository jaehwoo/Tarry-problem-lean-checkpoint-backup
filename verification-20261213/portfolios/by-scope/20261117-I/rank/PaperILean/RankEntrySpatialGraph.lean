import PaperILean.RankEntryRealJetBounds
import PaperILean.OriginalModelBoxNormalRoot

/-! The implicit spatial graph through the actual moved normal root.
The complex scale is explicit and its real restriction keeps the original
coordinates and the same implicit branch. -/

namespace PaperI.RankEntrySpatialGraph

open Set Metric RankEntryRealJetBounds

noncomputable def spatialPoint (u s : ℝ) (p : (ℂ × ℂ) × ℂ) : Fin 3 → ℂ :=
  ![p.2 + u, (s : ℂ)*p.1.1, (s : ℂ)*p.1.2]

noncomputable def equation {k : ℕ} (F : CoefficientSpace k) (n : ℕ)
    (u s : ℝ) (p : (ℂ × ℂ) × ℂ) : ℂ := originalComplexNormal F n (spatialPoint u s p)

noncomputable def cauchyConstant (hCauchy : PublishedPolydiscCauchyEstimates) (N : ℕ) : ℝ :=
  Classical.choose (hCauchy N)

theorem cauchyConstant_one (hCauchy : PublishedPolydiscCauchyEstimates) (N : ℕ) :
    1 ≤ cauchyConstant hCauchy N := (Classical.choose_spec (hCauchy N)).1

private theorem analytic_equation {k : ℕ} (F : CoefficientSpace k) (n : ℕ) (u s : ℝ)
    (S : Set ((ℂ × ℂ) × ℂ)) : AnalyticOnNhd ℂ (equation F n u s) S := by
  unfold equation
  apply originalComplexNormal_analytic
  intro i
  fin_cases i
  · exact analyticOnNhd_snd.add analyticOnNhd_const
  · exact analyticOnNhd_const.mul (analyticOnNhd_fst.comp analyticOnNhd_fst (mapsTo_univ _ _))
  · exact analyticOnNhd_const.mul (analyticOnNhd_snd.comp analyticOnNhd_fst (mapsTo_univ _ _))

theorem implicit_spatial_complex_graph (hIFT : PublishedQuantitativeHolomorphicImplicitFunction)
    (hCauchy : PublishedPolydiscCauchyEstimates) {k : ℕ} (F : CoefficientSpace k) (n : ℕ)
    (u s r : ℝ) (hr : 0 < r)
    (hz : equation F n u s (0,0) = 0)
    (hp : equation F (n+1) u s (0,0) ≠ 0)
    (hvar : ∀ p ∈ ball (0 : ℂ × ℂ) 2, ∀ w ∈ closedBall (0 : ℂ) r,
      ‖equation F (n+1) u s (p,w) - equation F (n+1) u s (0,0)‖ ≤
        ‖equation F (n+1) u s (0,0)‖/2)
    (hres : ∀ p ∈ ball (0 : ℂ × ℂ) 2,
      ‖equation F n u s (p,0)‖ ≤ ‖equation F (n+1) u s (0,0)‖*r/4) :
    ∃ b : (ℂ × ℂ) → ℂ, AnalyticOnNhd ℂ b (ball 0 2) ∧ b 0 = 0 ∧
      (∀ p ∈ ball (0 : ℂ × ℂ) 2, ‖b p‖ < r ∧ equation F n u s (p,b p)=0 ∧
        ‖equation F (n+1) u s (0,0)‖/2 ≤ ‖equation F (n+1) u s (p,b p)‖ ∧
        (∀ w ∈ closedBall (0 : ℂ) r, equation F n u s (p,w)=0 → w=b p)) ∧
      ∀ N : ℕ, ∀ j ≤ N, ∀ x : ℝ × ℝ,
        spatialEmbedding s x ∈ ball (0 : ℂ × ℂ) 1 →
          ‖iteratedFDeriv ℝ j (spatialHeight b s) x‖ ≤ cauchyConstant hCauchy N*r*‖spatialEmbedding s‖^j := by
  let a := equation F (n+1) u s (0,0)
  have hd (p : ℂ × ℂ) (w : ℂ) :
      HasDerivAt (fun v => equation F n u s (p,v)) (equation F (n+1) u s (p,w)) w :=
    originalComplexNormal_fiber_deriv F n u ((s : ℂ)*p.1) ((s : ℂ)*p.2) w
  obtain ⟨b,hba,hb⟩ := hIFT (equation F n u s) a 2 r hp (by norm_num) hr
    (analytic_equation F n u s _) (by
      intro p hpp w hw
      rw [(hd p w).deriv]
      exact hvar p hpp w hw) hres
  have hzero : (0 : ℂ × ℂ) ∈ ball 0 2 := mem_ball_self (by norm_num)
  have hb0 : b 0 = 0 := ((hb 0 hzero).2.2.2 0 (by simpa using hr.le) hz).symm
  refine ⟨b,hba,hb0,?_,?_⟩
  · intro p hpp
    obtain ⟨_,hDisc,hRoot,hUnique⟩ := hb p hpp
    have hV := hvar p hpp (b p) (by simpa [Metric.mem_closedBall, dist_zero_right] using hDisc.le)
    have hdiff := norm_sub_norm_le a (equation F (n+1) u s (p,b p))
    rw [norm_sub_rev] at hdiff
    refine ⟨hDisc,hRoot,?_,fun w hw => hUnique w (by simpa [mem_closedBall, dist_zero_right] using hw)⟩
    change ‖a‖/2 ≤ _
    linarith
  · intro N
    have hbounds := (Classical.choose_spec (hCauchy N)).2
    have hCauchyBound := hbounds b 2 1 r (by norm_num) (by norm_num) hr.le hba
      (fun p hpp => (hb p hpp).2.1.le)
    intro j hj x hx
    exact (scaled_real_graph_jet_bound hba (Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) hx) j).trans
      (mul_le_mul_of_nonneg_right (hCauchyBound j hj _ hx) (by positivity))

end PaperI.RankEntrySpatialGraph
