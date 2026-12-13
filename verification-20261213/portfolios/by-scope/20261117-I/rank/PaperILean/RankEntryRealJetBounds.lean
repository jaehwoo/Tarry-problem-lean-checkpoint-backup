import PaperILean.OriginalModelBoxTheorem
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Complex.OperatorNorm

/-! Transfer the derivative bound of the complex analytic graph to its
actual real spatial coordinates with the displayed scale change. -/

namespace PaperI.RankEntryRealJetBounds

open Set Metric

private theorem norm_real_jet_eq_complex {f : (ℂ × ℂ) → ℂ} {z : ℂ × ℂ}
    (ha : AnalyticAt ℂ f z) (n : ℕ) :
    ‖iteratedFDeriv ℝ n f z‖ = ‖iteratedFDeriv ℂ n f z‖ := by
  obtain ⟨p,r,hp⟩ := ha
  have hEq : iteratedFDeriv ℝ n f z = (iteratedFDeriv ℂ n f z).restrictScalars ℝ := by
    ext v
    rw [(hp.restrictScalars (𝕜 := ℝ)).iteratedFDeriv_eq_sum_of_completeSpace v]
    change (∑ σ : Equiv.Perm (Fin n), p n (fun i => v (σ i))) = iteratedFDeriv ℂ n f z v
    rw [hp.iteratedFDeriv_eq_sum_of_completeSpace v]
  rw [hEq, ContinuousMultilinearMap.norm_restrictScalars]

noncomputable def spatialEmbedding (scale : ℝ) : (ℝ × ℝ) →L[ℝ] (ℂ × ℂ) :=
  scale⁻¹ • originalNullRealEmbedding

noncomputable def spatialHeight (b : (ℂ × ℂ) → ℂ) (scale : ℝ) (x : ℝ × ℝ) : ℝ :=
  Complex.reCLM (b (spatialEmbedding scale x))

theorem scaled_real_graph_jet_bound {b : (ℂ × ℂ) → ℂ} {R scale : ℝ}
    (ha : AnalyticOnNhd ℂ b (ball 0 R)) {x : ℝ × ℝ}
    (hx : spatialEmbedding scale x ∈ ball 0 R) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (spatialHeight b scale) x‖ ≤
      ‖iteratedFDeriv ℂ n b (spatialEmbedding scale x)‖ * ‖spatialEmbedding scale‖^n := by
  let E := spatialEmbedding scale
  let S := ball (0 : ℂ × ℂ) R
  let T := E ⁻¹' S
  have hS : IsOpen S := isOpen_ball
  have hT : IsOpen T := hS.preimage E.continuous
  have hbs : ContDiffOn ℝ ⊤ b S := (ha.restrictScalars (𝕜 := ℝ)).contDiffOn hS.uniqueDiffOn
  have hg : ContDiffOn ℝ ⊤ (b ∘ E) T := hbs.comp_continuousLinearMap E
  have hright := E.iteratedFDerivWithin_comp_right hbs hS.uniqueDiffOn hT.uniqueDiffOn hx
    (show (n : WithTop ℕ∞) ≤ ⊤ from le_top)
  have hleft := Complex.reCLM.iteratedFDerivWithin_comp_left (hg x hx) hT.uniqueDiffOn hx
    (show (n : WithTop ℕ∞) ≤ ⊤ from le_top)
  have he : spatialHeight b scale = Complex.reCLM ∘ (b ∘ E) := rfl
  rw [← iteratedFDerivWithin_of_isOpen n hT hx, he, hleft, hright,
    iteratedFDerivWithin_of_isOpen n hS hx]
  calc
    _ ≤ ‖Complex.reCLM‖ * ‖(iteratedFDeriv ℝ n b (E x)).compContinuousLinearMap (fun _ => E)‖ :=
      Complex.reCLM.norm_compContinuousMultilinearMap_le _
    _ ≤ ‖iteratedFDeriv ℝ n b (E x)‖ * ‖E‖^n := by
      rw [Complex.reCLM_norm, one_mul]
      simpa using (iteratedFDeriv ℝ n b (E x)).norm_compContinuousLinearMap_le (fun _ => E)
    _ = _ := by rw [norm_real_jet_eq_complex (ha (E x) hx) n]

end PaperI.RankEntryRealJetBounds
