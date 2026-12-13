import PaperILean.OriginalGaussCutCollars

/-! When the cut lift is obtained by continuing a fixed original inner
label, selecting a larger chart at the cut must retain that label's root.
The continuation and the collar section agree on the joined segment. -/
noncomputable section
namespace PaperI
open Set Metric

theorem originalGauss_cut_label_retained {k n : ℕ} (F : CoefficientSpace k)
    {S : Set ℝ} {center : ℝ → Fin 2 → ℝ} {r : ℝ}
    (hr : 0 < r) {s : ℝ} (hs : s ∈ S) {a : Fin 2 → ℝ}
    (ha : dist a (center s) ≤ r / 4)
    (B b : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (hB : ContinuousOn B (originalGaussCutCollar S center r))
    (hBroot : ∀ q ∈ originalGaussCutCollar S center r,
      B q ∈ originalGaussRegularRootSet F n (q 0) (q 1))
    (hb : ContinuousOn b (ball a (2*r)))
    (hbroot : ∀ q ∈ ball a (2*r), b q ∈ originalGaussRegularRootSet F n (q 0) (q 1))
    (hmatch : B (center s) = b (center s)) :
    a ∈ originalGaussCutCollar S center r ∧ B a = b a ∧
      ball a (3*r/4) ⊆ originalGaussCutCollar S center r := by
  have hsub : ball (center s) r ⊆ originalGaussCutCollar S center r :=
    subset_iUnion₂_of_subset s hs Subset.rfl
  have haB : a ∈ ball (center s) r := mem_ball.mpr (ha.trans_lt (by linarith))
  have hz : center s ∈ ball a (2*r) := by
    exact mem_ball.mpr (by rw [dist_comm]; linarith)
  let U := ball (center s) r ∩ ball a (2*r)
  have hU : IsPreconnected U := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  have hEq := originalGauss_regular_sections_eqOn F n hU
    (hB.mono (inter_subset_left.trans hsub)) (hb.mono inter_subset_right)
    (fun q hq => hBroot q (hsub hq.1)) (fun q hq => hbroot q hq.2)
    (a := center s) ⟨mem_ball_self hr,hz⟩ hmatch
  exact ⟨hsub haB,hEq ⟨haB,mem_ball_self (by linarith)⟩,
    originalGauss_cut_collar_ball_subset hs ha⟩

end PaperI
