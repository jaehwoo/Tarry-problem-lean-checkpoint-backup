import PaperILean.OriginalGaussCutAtlas

/-! The original small-ball transport and its use at a cut. The local
predicate is on an actual full lifted point; no global root order is
required for the outer section or the near/far decomposition. -/
noncomputable section
namespace PaperI
open Set Metric

def OriginalGaussRetainedBall {k : ℕ} (F : CoefficientSpace k) (n : ℕ)
    (outer : OriginalGaussPlane → OriginalGaussPlane → Prop)
    (a w : OriginalGaussPlane) (R : ℝ) (b : OriginalGaussPlane → OriginalGaussPlane) : Prop :=
  b a = w ∧ ContinuousOn b (ball a R) ∧
    ∀ q ∈ ball a R, b q ∈ originalGaussRegularRootSet F n (q 0) (q 1) ∧ outer q (b q)

def originalGaussRelevantCutLift {k : ℕ} (F : CoefficientSpace k) (n : ℕ)
    (inner outer : OriginalGaussPlane → OriginalGaussPlane → Prop)
    (cuts : Set OriginalGaussPlane) (r : ℝ) (s v : OriginalGaussPlane) : Prop :=
  s ∈ cuts ∧ ∃ a w, inner a w ∧ dist a s ≤ r/4 ∧
    ∃ b, OriginalGaussRetainedBall F n outer a w (5*r) b ∧ b s = v

theorem originalGauss_relevant_cut_has_retained_ball {k : ℕ} (F : CoefficientSpace k)
    (n : ℕ) (inner outer : OriginalGaussPlane → OriginalGaussPlane → Prop)
    (cuts : Set OriginalGaussPlane) (r : ℝ) (hr : 0 < r)
    (s v : OriginalGaussPlane) (h : originalGaussRelevantCutLift F n inner outer cuts r s v) :
    ∃ b, OriginalGaussRetainedBall F n outer s v (4*r) b := by
  obtain ⟨_,a,w,_,hnear,b,⟨hbw,hb,hreg⟩,hbs⟩ := h
  obtain ⟨_,hcont,_,hreg'⟩ :=
    originalGauss_transported_cut_inherits_ball F n outer a w s r hr hnear b hb hbw hreg
  exact ⟨b,hbs,hcont,hreg'⟩

theorem originalGauss_relevant_cut_fibers_finite
    (hBez : PublishedBivariateNonsingularBezout) {k m : ℕ} (F : CoefficientSpace k)
    (hm : 2 ≤ m) (hmk : m ≤ k/2)
    (inner outer : OriginalGaussPlane → OriginalGaussPlane → Prop)
    (cuts : Set OriginalGaussPlane) (r : ℝ) (hr : 0 < r) (s : OriginalGaussPlane) :
    {v | originalGaussRelevantCutLift F (m-1) inner outer cuts r s v}.Finite := by
  obtain ⟨bounds,hbounds,_⟩ := published_originalGauss_regular_root_count hBez F m hm hmk (s 0) (s 1)
  apply bounds.finite_toSet.subset
  intro v hv
  obtain ⟨b,hb,hcont,hreg⟩ :=
    originalGauss_relevant_cut_has_retained_ball F (m-1) inner outer cuts r hr s v hv
  apply (hbounds v).mpr
  rw [← hb]
  exact (hreg s (mem_ball_self (by linarith : 0 < 4*r))).1

theorem originalGauss_inner_root_near_cut_retains_lift {k : ℕ} (F : CoefficientSpace k)
    (n : ℕ) (inner outer : OriginalGaussPlane → OriginalGaussPlane → Prop)
    (cuts : Set OriginalGaussPlane) (r : ℝ)
    (a w s : OriginalGaussPlane)
    (ha : inner a w) (hs : s ∈ cuts) (hnear : dist a s ≤ r/4)
    (b : OriginalGaussPlane → OriginalGaussPlane)
    (hb : OriginalGaussRetainedBall F n outer a w (5*r) b) :
    originalGaussRelevantCutLift F n inner outer cuts r s (b s) :=
  ⟨hs,a,w,ha,hnear,b,hb,rfl⟩

/-- Away from all chart frontiers, retain the very same chart section.
An open original inner ball supplies a genuine open buffer even when the
label saturates an inner inequality. -/
theorem originalGauss_interior_chart_same_root {k : ℕ} (F : CoefficientSpace k) (n : ℕ)
    (outer : OriginalGaussPlane → OriginalGaussPlane → Prop)
    (chart : Set OriginalGaussPlane) (branch b : OriginalGaussPlane → OriginalGaussPlane)
    (a w : OriginalGaussPlane) (r R : ℝ) (hr : 0 < r) (hrR : r ≤ R)
    (hsub : ball a r ⊆ chart) (hb : OriginalGaussRetainedBall F n outer a w R b)
    (hbranch : ContinuousOn branch chart) (hreg : ∀ q ∈ chart,
      branch q ∈ originalGaussRegularRootSet F n (q 0) (q 1)) (hstart : branch a = w) :
    EqOn branch b (ball a r) ∧
      ball a r ⊆ {q | q ∈ interior chart ∧ outer q (branch q)} := by
  have hsr := ball_subset_ball hrR (x := a)
  have heq := originalGauss_regular_sections_eqOn F n (convex_ball a r).isPreconnected
    (hbranch.mono hsub) (hb.2.1.mono hsr) (fun q hq => hreg q (hsub hq))
    (fun q hq => (hb.2.2 q (hsr hq)).1) (mem_ball_self hr) (hstart.trans hb.1.symm)
  refine ⟨heq,fun q hq => ⟨interior_maximal hsub isOpen_ball hq,?_⟩⟩
  rw [heq hq]
  exact (hb.2.2 q (hsr hq)).2

end PaperI
