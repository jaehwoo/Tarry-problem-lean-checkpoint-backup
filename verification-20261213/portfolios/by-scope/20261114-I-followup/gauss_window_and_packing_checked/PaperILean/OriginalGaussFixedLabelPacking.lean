import PaperILean.OriginalGaussSheetPacking
import PaperILean.SectionIntervalTransport
import PaperILean.FixedDRelativeStage
import PaperILean.OriginalGaussRelativeFrameIntegration

/-! Transfer packing to the unchanged fixed indexed labels, via their
actual comparison frames and a common regular root on a short arc. -/
noncomputable section
namespace PaperI
open Set Filter SectionIntervalTransport FixedDRelativeStage
open scoped Topology
set_option maxSynthPendingDepth 4

theorem originalGauss_actual_path_relative_size
    (c Y : (Fin 2 → ℝ) → ℝ) (q u : ℝ → Fin 2 → ℝ) (a z : ℝ) (haz : a ≤ z)
    (hu : ContinuousOn u (Icc a z)) (hq : ∀ t ∈ Icc a z, HasDerivAt q (u t) t)
    (hc : ∀ t ∈ Icc a z, ContDiffAt ℝ 3 c ![Y (q t),q t 1])
    (hY : ∀ t ∈ Icc a z, ContDiffAt ℝ 1 Y (q t))
    (hr : ∀ t ∈ Icc a z, originalGaussR c ![Y (q t),q t 1] ≠ 0)
    (hright : ∀ t ∈ Icc a z, ∀ᶠ v in 𝓝 (q t), originalGaussCy c ![Y v,v 1]=v 0)
    (M : ℝ) (hM : 1 ≤ M)
    (h2 : ∀ t ∈ Icc a z, ‖fderiv ℝ (fderiv ℝ c) ![Y (q t),q t 1]‖ ≤ M^6)
    (h3 : ∀ t ∈ Icc a z, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c)) ![Y (q t),q t 1]‖ ≤ 4*M^10)
    (hi : ∀ t ∈ Icc a z, |(originalGaussR c ![Y (q t),q t 1])⁻¹| ≤ M) :
    let T := 384*M^33*(∫ t in a..z, ‖u t‖)
    let R := T*(1+T)^2
    relativeMatrixSize (originalGaussFrameField c Y (q a)) (originalGaussFrameField c Y (q z)) ≤
      16*(1+R)+16*(1+R*(1+R)^2) := by
  let T := 384*M^33*(∫ t in a..z, ‖u t‖)
  let R := T*(1+T)^2
  let f := originalGaussFrameField c Y (q a)
  let g := originalGaussFrameField c Y (q z)
  obtain ⟨hforward,hreverse⟩ :=
    originalGauss_graph_jets_relative_frame_bounds c Y q u a z haz hu hq hc hY hr hright M hM h2 h3 hi
  have he : ‖originalUpperRelativeFrame f g‖+1 ≤ 1+R := by
    change ‖originalUpperRelativeFrame f g‖ ≤ R at hforward
    linarith
  have hrev : ‖originalUpperRelativeFrame g f‖+1 ≤ 1+R*(1+R)^2 := by
    change ‖originalUpperRelativeFrame g f‖ ≤ R*(1+R)^2 at hreverse
    linarith
  exact add_le_add (homogeneous_matrix_HS_bound _ _ he) (homogeneous_matrix_HS_bound _ _ hrev)

theorem originalGauss_square_packing_at_fixed_labels
    (hBezout : PublishedBivariateNonsingularBezout) {k m : ℕ}
    (F : CoefficientSpace k) (hm : 2 ≤ m) (hmk : m ≤ k/2)
    {ι : Type*} (J : Finset ι) (a : Fin 2 → ℝ)
    (fixed normalized : ι → Fin 6 → ℝ) (root : ι → Fin 2 → ℝ)
    (P eF eS Λ exponent : ℝ) (hP : 2 ≤ P) (hΛ : 0 ≤ Λ)
    (hscale : 2 ≤ P^(2*eF+eS))
    (hroot : ∀ j ∈ J, root j ∈ originalGaussRegularRootSet F (m-1) (a 0) (a 1))
    (hnorm : ∀ j ∈ J, relativeMatrixSize (normalized j) (fixed j) ≤ P^eF)
    (hconnect : ∀ i ∈ J, ∀ j ∈ J, root i = root j →
      relativeMatrixSize (normalized i) (normalized j) ≤ P^eS)
    (hpack : ∀ i ∈ J, ∀ R : ℝ, 2 ≤ R →
      ((J.filter (fun j => ExceptionalFiberPackingStage.relativeNeighborhoodRadius (fixed i) (fixed j) ≤ R)).card : ℝ)
        ≤ Λ * R^exponent) :
    (J.card : ℝ) ≤ (((k-m+1)*((k-m+1)-1) : ℕ) : ℝ) * (Λ * (P^(2*eF+eS))^exponent) := by
  classical
  apply originalGauss_indexed_fiber_packing hBezout F hm hmk J a root hroot _ (by positivity)
  intro i hi
  apply le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (hpack i hi _ hscale)
  intro j hj
  obtain ⟨hjJ,heq⟩ := Finset.mem_filter.mp hj
  apply Finset.mem_filter.mpr
  exact ⟨hjJ,relative_neighborhood_three_links (fixed i) (normalized i) (normalized j) (fixed j)
    P eF eS (by linarith) (hnorm i hi) (hconnect i hi j hjJ heq) (hnorm j hjJ)⟩

end PaperI
