import PaperILean.OriginalGaussCutSkeleton
import PaperILean.OriginalGaussCutCatalogueFormat
import PaperILean.PlanarSquaredDistanceBand

/-! Glue finitely many actual cut tags and interior tags into the buffered
domains used by I1242. Distinct regular lifts over the same planar point
remain eligible for distinct tags. -/
noncomputable section
namespace PaperI
open Set Metric FirstOrder
open Filter
open scoped Topology
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

abbrev OriginalGaussEuclideanPlane := EuclideanSpace ℝ (Fin 2)

theorem originalGauss_euclidean_dist_controls_max (x y : OriginalGaussPlane) :
    dist x y ≤ dist ((WithLp.equiv 2 (Fin 2 → ℝ)).symm x)
      ((WithLp.equiv 2 (Fin 2 → ℝ)).symm y) := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  rw [Real.dist_eq]
  apply (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp
  rw [← planarSquaredDist_eq_dist_sq,sq_abs]
  fin_cases i
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

theorem originalGauss_buffer_to_euclidean_infDist {E : Set OriginalGaussPlane}
    (hE : Bornology.IsBounded ((WithLp.equiv 2 (Fin 2 → ℝ)).symm '' E))
    (a : OriginalGaussPlane) (r : ℝ) (ha : ball a r ⊆ E) :
    r ≤ Metric.infDist ((WithLp.equiv 2 (Fin 2 → ℝ)).symm a)
      (((WithLp.equiv 2 (Fin 2 → ℝ)).symm '' E)ᶜ) := by
  apply (Metric.le_infDist (planar_compl_nonempty_of_isBounded hE)).mpr
  intro q hq
  have hn : (WithLp.equiv 2 (Fin 2 → ℝ)) q ∉ E := by
    intro hh
    exact hq ⟨_,hh,Equiv.symm_apply_apply _ _⟩
  have hr : r ≤ dist a ((WithLp.equiv 2 (Fin 2 → ℝ)) q) :=
    le_of_not_gt fun h => hn (ha (mem_ball.mpr (by rwa [dist_comm])))
  have h := originalGauss_euclidean_dist_controls_max a ((WithLp.equiv 2 (Fin 2 → ℝ)) q)
  rw [Equiv.symm_apply_apply] at h
  exact hr.trans h

theorem originalGauss_interior_admissible_isOpen {E : Set OriginalGaussPlane}
    (hE : IsOpen E) (outer : OriginalGaussPlane → OriginalGaussPlane → Prop)
    (branch : OriginalGaussPlane → OriginalGaussPlane)
    (hB : ContinuousOn branch E)
    (hOuter : IsOpen {v : OriginalGaussPlane × OriginalGaussPlane | outer v.1 v.2}) :
    IsOpen {a | a ∈ E ∧ outer a (branch a)} := by
  rw [isOpen_iff_mem_nhds]
  rintro a ⟨ha,ho⟩
  have hOn : ContinuousOn (fun a => (a,branch a)) E := continuousOn_id.prodMk hB
  have hPre := (hOn.continuousAt (hE.mem_nhds ha)).preimage_mem_nhds
    (hOuter.mem_nhds (show (a,branch a) ∈ {v | outer v.1 v.2} from ho))
  exact inter_mem (hE.mem_nhds ha) hPre

structure OriginalGaussBufferedChart {k : ℕ} (F : CoefficientSpace k) (n : ℕ)
    (outer : OriginalGaussPlane → OriginalGaussPlane → Prop) where
  domain : Set OriginalGaussPlane
  root : OriginalGaussPlane → OriginalGaussPlane
  open_domain : IsOpen domain
  continuous : ContinuousOn root domain
  retained : ∀ q ∈ domain, root q ∈ originalGaussRegularRootSet F n (q 0) (q 1) ∧ outer q (root q)
  bounded : Bornology.IsBounded ((WithLp.equiv 2 (Fin 2 → ℝ)).symm '' domain)

def OriginalGaussBufferedChart.Eligible {k : ℕ} {F : CoefficientSpace k} {n : ℕ}
    {outer : OriginalGaussPlane → OriginalGaussPlane → Prop}
    (C : OriginalGaussBufferedChart F n outer) (a w : OriginalGaussPlane) (r : ℝ) : Prop :=
  ball a r ⊆ C.domain ∧ C.root a = w

theorem originalGauss_cut_chart_eligibility {k : ℕ} (F : CoefficientSpace k) (n : ℕ)
    (outer : OriginalGaussPlane → OriginalGaussPlane → Prop)
    {S : Set ℝ} (hS : OrdConnected S)
    (i : Fin 2) (center root : ℝ → OriginalGaussPlane)
    (hcoord : ∀ t ∈ S, center t i = t) (hc : ContinuousOn center S)
    (hm : ∀ j, MonotoneOn (fun t => center t j) S ∨ AntitoneOn (fun t => center t j) S)
    (hroot : ContinuousOn root S) (r : ℝ) (hr : 0 < r)
    (hbound : Bornology.IsBounded ((WithLp.equiv 2 (Fin 2 → ℝ)).symm '' originalGaussCutCollar S center r))
    (hsection : ∀ t ∈ S, ∃ b, OriginalGaussRetainedBall F n outer (center t) (root t) (4*r) b) :
    ∃ C : OriginalGaussBufferedChart F n outer, C.domain = originalGaussCutCollar S center r ∧
      ∀ t ∈ S, ∀ a w, dist a (center t) ≤ r/4 →
        ∀ b, OriginalGaussRetainedBall F n outer a w (5*r) b → b (center t) = root t →
          C.Eligible a w (r/4) := by
  classical
  let branch : ℝ → OriginalGaussPlane → OriginalGaussPlane :=
    fun t => if h : t ∈ S then (hsection t h).choose else fun _ => 0
  have hb (t) (ht : t ∈ S) : OriginalGaussRetainedBall F n outer (center t) (root t) (4*r) (branch t) := by
    simpa only [branch,dif_pos ht] using (hsection t ht).choose_spec
  obtain ⟨B,hB,hBret,_,hBLabel⟩ :=
    originalGauss_lift_monotone_cut_collar F n hS i center hcoord hc hm r hr root hroot outer branch
      (fun t ht => (hb t ht).2.1) (fun t ht => (hb t ht).1) (fun t ht => (hb t ht).2.2)
  let C : OriginalGaussBufferedChart F n outer :=
    ⟨originalGaussCutCollar S center r,B,originalGaussCutCollar_isOpen S center r,hB,hBret,hbound⟩
  refine ⟨C,rfl,?_⟩
  intro t ht a w ha b hb₀ hcut
  obtain ⟨hLabel,hBuffer⟩ := hBLabel t ht a ha b hb₀.2.1 (fun q hq => (hb₀.2.2 q hq).1) hcut
  exact ⟨(ball_subset_ball (by linarith : r/4 ≤ 3*r/4)).trans hBuffer,hLabel.trans hb₀.1⟩

theorem originalGauss_interior_chart_eligibility
    {α J : Type*} {k : ℕ} (F : CoefficientSpace k) (n : ℕ)
    (charts : J → Set ((α ⊕ Fin 2) → ℝ)) (p : α → ℝ) (j : J)
    (a w : OriginalGaussPlane) (outer : OriginalGaussPlane → OriginalGaussPlane → Prop)
    (hOuter : IsOpen {v : OriginalGaussPlane × OriginalGaussPlane | outer v.1 v.2})
    (branch : OriginalGaussPlane → OriginalGaussPlane)
    (hbranch : ContinuousOn branch (projectionFiber (charts j) p))
    (hreg : ∀ q ∈ projectionFiber (charts j) p,
      branch q ∈ originalGaussRegularRootSet F n (q 0) (q 1))
    (hbound : Bornology.IsBounded ((WithLp.equiv 2 (Fin 2 → ℝ)).symm '' projectionFiber (charts j) p))
    (r : ℝ) (hr : 0 < r)
    (ha : a ∈ projectionFiber (charts j) p) (hw : branch a = w)
    (hfar : ¬∃ s ∈ projectionFiber (originalGaussCutSkeleton charts) p, dist a s ≤ r/4)
    (b : OriginalGaussPlane → OriginalGaussPlane) (hb : OriginalGaussRetainedBall F n outer a w (5*r) b) :
    ∃ C : OriginalGaussBufferedChart F n outer,
      C.domain = {q | q ∈ interior (projectionFiber (charts j) p) ∧ outer q (branch q)} ∧
      C.root = branch ∧ C.Eligible a w (r/4) := by
  let E := {q | q ∈ interior (projectionFiber (charts j) p) ∧ outer q (branch q)}
  have hsub : E ⊆ projectionFiber (charts j) p := fun _ h => interior_subset h.1
  have hE : IsOpen E :=
    originalGauss_interior_admissible_isOpen isOpen_interior outer branch (hbranch.mono interior_subset) hOuter
  have hfar' := originalGauss_far_from_cut_inside_chart charts p j a r hr ha hfar
  have hBall := (originalGauss_interior_chart_same_root F n outer (projectionFiber (charts j) p)
    branch b a w (r/4) (5*r) (by positivity) (by linarith)
    (hfar'.trans interior_subset) hb hbranch hreg hw).2
  let C : OriginalGaussBufferedChart F n outer := ⟨E,branch,hE,hbranch.mono hsub,
    fun q hq => ⟨hreg q (hsub hq),hq.2⟩,hbound.subset (image_mono hsub)⟩
  exact ⟨C,rfl,rfl,hBall,hw⟩

end PaperI
