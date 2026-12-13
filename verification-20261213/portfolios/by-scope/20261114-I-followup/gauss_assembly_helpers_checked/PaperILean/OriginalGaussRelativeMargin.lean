import PaperILean.OriginalGaussCoefficientMargin
import PaperILean.OriginalGaussRelativeFrameIntegration
import PaperILean.OriginalGaussCoefficientPerturbation

/-! Transport the full coefficient and model-distance margins along the
actual Gauss frame field on one short intrinsic path. -/
set_option maxSynthPendingDepth 4
noncomputable section
namespace PaperI
open Filter Set
open scoped Topology

theorem originalGauss_complete_windows_along_actual_path (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (F Model : CoefficientSpace k)
      (c Y : (Fin 2 → ℝ) → ℝ) (q u : ℝ → Fin 2 → ℝ) (a z H e δ M : ℝ),
      a ≤ z → 1 ≤ H → 0 < δ → 1 ≤ M →
      ContinuousOn u (Icc a z) →
      (∀ t ∈ Icc a z, HasDerivAt q (u t) t) →
      (∀ t ∈ Icc a z, ContDiffAt ℝ 3 c ![Y (q t),q t 1]) →
      (∀ t ∈ Icc a z, ContDiffAt ℝ 1 Y (q t)) →
      (∀ t ∈ Icc a z, originalGaussR c ![Y (q t),q t 1] ≠ 0) →
      (∀ t ∈ Icc a z, ∀ᶠ v in 𝓝 (q t), originalGaussCy c ![Y v,v 1]=v 0) →
      (∀ t ∈ Icc a z, ‖fderiv ℝ (fderiv ℝ c) ![Y (q t),q t 1]‖ ≤ M^6) →
      (∀ t ∈ Icc a z, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c)) ![Y (q t),q t 1]‖ ≤ 4*M^10) →
      (∀ t ∈ Icc a z, |(originalGaussR c ![Y (q t),q t 1])⁻¹| ≤ M) →
      let ga := originalGaussFrameField c Y (q a)
      let gz := originalGaussFrameField c Y (q z)
      coefficientEuclideanNorm (originalUpperCoefficientPullback F ga) ≤ H →
      coefficientEuclideanNorm (originalUpperCoefficientPullback F ga - Model) ≤ e →
      let L := 384 * M^33 * (∫ t in a..z, ‖u t‖)
      L * (1+L)^2 ≤ min 1 (δ / (C*H)) →
      coefficientEuclideanNorm (originalUpperCoefficientPullback F gz) ≤ H + δ ∧
      coefficientEuclideanNorm (originalUpperCoefficientPullback F gz - Model) ≤ e + δ := by
  obtain ⟨C,hC,hWindow⟩ := originalGauss_complete_pullback_window k
  refine ⟨C,hC,?_⟩
  intro F Model c Y q u a z H e δ M haz hH hδ hM hu hq hc hY hr hright h2 h3 hi
    ga gz hF hModel L hL
  have hRel := (originalGauss_graph_jets_relative_frame_bounds c Y q u a z haz hu hq hc hY
    hr hright M hM h2 h3 hi).1
  change ‖originalUpperRelativeFrame ga gz‖ ≤ L*(1+L)^2 at hRel
  have hEnd := hWindow (originalUpperCoefficientPullback F ga) Model H e δ hH hδ hF hModel
    (originalUpperRelativeFrame ga gz)
    ((hRel.trans hL).trans (min_le_left _ _)) ((hRel.trans hL).trans (min_le_right _ _))
  rwa [originalUpperCoefficientPullback_relative] at hEnd

end PaperI
