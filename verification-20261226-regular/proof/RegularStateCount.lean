import QPatchVolume
import QPoseTransfer
import RootPersistence
import RootDimension

/-! Paper II, Lemma 3.11, lines 506–525. For II520 the application only
requires a finite uniform bound, and the ninth-power perturbation gives one.
We do not assert the sharper degree-eight Bézout estimate from S517. -/
noncomputable section
namespace PaperII.Chart
open PaperI PaperII.Regular

theorem regular_root_bound : BezoutSix (9^6) := by
  intro p hp ι _ g gi hz hr
  have hf : ContDiff ℝ 1 (system p) := contDiff_pi.mpr fun i => polynomial_smooth (p i)
  obtain ⟨t,ht,q,hqi,hq⟩ := regular_roots_persist (system p) hf ι g gi hz hr
  exact Reduction.perturbed_card q hqi p hp ht (fun j i => congrFun (hq j) i)

theorem chart_volume : PatchVolume := patch_volume_of_fiber (by decide) regular_root_bound

theorem projected_volume : ProjectedVolume := projected_volume_of_patch chart_volume

theorem regular_volume : NormalizedVolume := normalized_volume_of_projected projected_volume

/-- The cap R₀ is a fixed bound on physical centers and fine side lengths.
No lower bound on a side ratio or on any of the three lengths occurs.
Separation uses the normalized relative shift of each ordered pair. -/
theorem regular_state_count (R₀ K : ℝ) (hR : 1 ≤ R₀) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : Sides), (∀ i, E.e i ≤ R₀) →
      ∀ (P : Vec → ℝ) (S : Set Pose) (H σ a : ℝ),
        1 ≤ H → 0 < σ → σ ≤ 1 → 0 < a → a ≤ 1 →
        (∀ p ∈ S, ∀ q ∈ S, p ≠ q → a ≤ ‖rel (frame E p) (frame E q)‖) →
        (∀ p ∈ S, ‖p.1‖ ≤ R₀ ∧ ∃ f : Jet, Realizes P (frame E p) f ∧
          ‖f.1‖ ≤ H ∧ ‖f.2‖ ≤ K ∧
          (Lower (J E.e (shapeRatios E) f) σ ∨ Lower (higherJ (shapeRatios E) f) σ)) →
        S.Finite ∧ (S.ncard : ℝ) ≤ C*H^9/(a^6*σ^12) :=
  regular_count_of_volume regular_volume R₀ K hR hK

/-- Same estimate under normalized Euclidean and operator window separation. -/
theorem regular_window_count (R₀ K : ℝ) (hR : 1 ≤ R₀) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : Sides), (∀ i, E.e i ≤ R₀) →
      ∀ (P : Vec → ℝ) (S : Set Pose) (H σ a : ℝ),
        1 ≤ H → 0 < σ → σ ≤ 1 → 0 < a → a ≤ 1 →
        (∀ p ∈ S, ∀ q ∈ S, p ≠ q → q ∉ window E p a) →
        (∀ p ∈ S, ‖p.1‖ ≤ R₀ ∧ ∃ f : Jet, Realizes P (frame E p) f ∧
          ‖f.1‖ ≤ H ∧ ‖f.2‖ ≤ K ∧
          (Lower (J E.e (shapeRatios E) f) σ ∨ Lower (higherJ (shapeRatios E) f) σ)) →
        S.Finite ∧ (S.ncard : ℝ) ≤ C*H^9/(a^6*σ^12) := by
  obtain ⟨C,hc,m⟩ := regular_state_count R₀ K hR hK
  refine ⟨C*4^6,by positivity,?_⟩
  intro E he P S H σ a hh hs hs' ha ha' sep data
  have sep' (p) (hp : p ∈ S) (q) (hq : q ∈ S) (ne : p ≠ q) :
      a/4 ≤ ‖rel (frame E p) (frame E q)‖ := by
    by_contra! h
    have w := relative_in_window E p q (show 0 < a/4 by positivity) h.le
    rw [show (4:ℝ)*(a/4) = a by ring] at w
    exact sep p hp q hq ne w
  obtain ⟨hf,hf'⟩ := m E he P S H σ (a/4) hh hs hs' (by positivity) (by linarith) sep' data
  refine ⟨hf,hf'.trans_eq ?_⟩
  field_simp
  ring

#print axioms regular_root_bound
#print axioms chart_volume
#print axioms projected_volume
#print axioms regular_volume
#print axioms regular_state_count
#print axioms regular_window_count
