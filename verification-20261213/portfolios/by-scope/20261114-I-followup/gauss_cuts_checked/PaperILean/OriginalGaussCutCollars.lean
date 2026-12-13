import PaperILean.OriginalGaussSelectedRegularity
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Connected.Clopen

/-! Continuation from regular lifted cut arcs in I1319, given full-parent
balls of radius 4r. The union of the radius-r balls carries one root section.
The result applies to a one-point cut, an open arc, or a closed arc. -/
noncomputable section
namespace PaperI
open Filter Metric Set
open scoped Topology

theorem originalGauss_regular_sections_eqOn {k : ℕ} (F : CoefficientSpace k) (n : ℕ)
    {S : Set (Fin 2 → ℝ)} (hS : IsPreconnected S)
    {b c : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hb : ContinuousOn b S) (hc : ContinuousOn c S)
    (hrootb : ∀ q ∈ S, b q ∈ originalGaussRegularRootSet F n (q 0) (q 1))
    (hrootc : ∀ q ∈ S, c q ∈ originalGaussRegularRootSet F n (q 0) (q 1))
    {a : Fin 2 → ℝ} (ha : a ∈ S) (heq : b a = c a) : EqOn b c S := by
  letI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  let U : Set S := {q | b q = c q}
  have hClosed : IsClosed U := isClosed_eq hb.restrict hc.restrict
  have hOpen : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro q hq
    have h := originalGauss_selected_overlap_unique F n S S b c q.val
      q.property (hb q.val q.property) (hc q.val q.property) hq hrootb hrootc
    rw [inter_self] at h
    rw [nhds_subtype_eq_comap_nhdsWithin]
    exact Filter.Eventually.comap h Subtype.val
  have hU : U = univ := IsClopen.eq_univ ⟨hClosed, hOpen⟩ ⟨⟨a, ha⟩, heq⟩
  intro q hq
  have hq' : (⟨q, hq⟩ : S) ∈ U := hU.symm ▸ mem_univ _
  exact hq'

def originalGaussCutCollar (S : Set ℝ) (center : ℝ → Fin 2 → ℝ) (r : ℝ) :
    Set (Fin 2 → ℝ) := ⋃ s ∈ S, ball (center s) r

theorem originalGaussCutCollar_isOpen (S : Set ℝ) (center : ℝ → Fin 2 → ℝ) (r : ℝ) :
    IsOpen (originalGaussCutCollar S center r) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball

theorem originalGauss_lift_cut_collar {k : ℕ} (F : CoefficientSpace k) (n : ℕ)
    {S : Set ℝ} (hS : OrdConnected S)
    (i : Fin 2) (center : ℝ → Fin 2 → ℝ)
    (hcoord : ∀ s ∈ S, center s i = s) (hlip : LipschitzOnWith 1 center S)
    (r : ℝ) (hr : 0 < r) (root : ℝ → Fin 2 → ℝ)
    (hroot : ContinuousOn root S)
    (A : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop)
    (branch : ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ)
    (hbranch : ∀ s ∈ S, ContinuousOn (branch s) (ball (center s) (4 * r)))
    (hanchor : ∀ s ∈ S, branch s (center s) = root s)
    (hregular : ∀ s ∈ S, ∀ q ∈ ball (center s) (4 * r),
      branch s q ∈ originalGaussRegularRootSet F n (q 0) (q 1) ∧ A q (branch s q)) :
    ∃ B : (Fin 2 → ℝ) → Fin 2 → ℝ,
      ContinuousOn B (originalGaussCutCollar S center r) ∧
      (∀ q ∈ originalGaussCutCollar S center r,
        B q ∈ originalGaussRegularRootSet F n (q 0) (q 1) ∧ A q (B q)) ∧
      ∀ s ∈ S, EqOn B (branch s) (ball (center s) r) := by
  classical
  have hlift (s) (hs : s ∈ S) :
      ball (center s) r ⊆ originalGaussCutCollar S center r :=
    subset_iUnion₂_of_subset s hs (Subset.rfl)
  have hsmall (s) : ball (center s) r ⊆ ball (center s) (4 * r) :=
    ball_subset_ball (by linarith)
  have hrootRegular (t) (ht : t ∈ S) :
      root t ∈ originalGaussRegularRootSet F n (center t 0) (center t 1) := by
    rw [← hanchor t ht]
    exact (hregular t ht _ (mem_ball_self (by linarith))).1
  have hagree (s t) (hs : s ∈ S) (ht : t ∈ S) :
      EqOn (branch s) (branch t) (ball (center s) r ∩ ball (center t) r) := by
    intro q hq
    have hd : dist (center s) (center t) < 2 * r := by
      have h := dist_triangle_right (center s) (center t) q
      rw [dist_comm (center s) q, dist_comm (center t) q] at h
      exact h.trans_lt (by
        have h1 := mem_ball.mp hq.1
        have h2 := mem_ball.mp hq.2
        linarith)
    have hst : dist s t ≤ dist (center s) (center t) := by
      simpa only [hcoord s hs, hcoord t ht] using dist_le_pi_dist (center s) (center t) i
    have hinter := hS.uIcc_subset hs ht
    have hcontCenter : ContinuousOn center (uIcc s t) := hlip.continuousOn.mono hinter
    have hnear : ∀ v ∈ uIcc s t, center v ∈ ball (center s) (4 * r) := by
      intro v hv
      have hl := hlip.dist_le_mul v (hinter hv) s hs
      have hreal : dist v s ≤ dist t s := by
        rw [dist_comm v s, dist_comm t s]
        exact Real.dist_left_le_of_mem_uIcc hv
      rw [NNReal.coe_one, one_mul] at hl
      exact mem_ball.mpr (hl.trans_lt (hreal.trans_lt (by
        rw [dist_comm t s]
        linarith [hst])))
    have hConnect : IsPreconnected (center '' uIcc s t) :=
      (convex_uIcc s t).isPreconnected.image center hcontCenter
    have himage : center '' uIcc s t ⊆ ball (center s) (4 * r) :=
      image_subset_iff.mpr hnear
    let transported : (Fin 2 → ℝ) → Fin 2 → ℝ := fun v => root (v i)
    have htransported : ContinuousOn transported (center '' uIcc s t) := by
      apply hroot.comp (continuous_apply i).continuousOn
      rintro _ ⟨v, hv, rfl⟩
      change center v i ∈ S
      rw [hcoord v (hinter hv)]
      exact hinter hv
    have htransportedRegular : ∀ v ∈ center '' uIcc s t,
        transported v ∈ originalGaussRegularRootSet F n (v 0) (v 1) := by
      rintro _ ⟨v, hv, rfl⟩
      simpa only [transported, hcoord v (hinter hv)] using hrootRegular v (hinter hv)
    have hAtT : branch s (center t) = branch t (center t) := by
      rw [hanchor t ht]
      have hEq := originalGauss_regular_sections_eqOn F n hConnect
        ((hbranch s hs).mono himage) htransported
        (fun v hv => (hregular s hs v (himage hv)).1) htransportedRegular
        (a := center s) ⟨s, left_mem_uIcc, rfl⟩
        (by simpa only [transported, hcoord s hs] using hanchor s hs)
        ⟨t, right_mem_uIcc, rfl⟩
      simpa only [transported, hcoord t ht] using hEq
    let U := ball (center s) (4 * r) ∩ ball (center t) (4 * r)
    have hU : IsPreconnected U := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    have htu : center t ∈ U :=
      ⟨mem_ball.mpr (by rw [dist_comm]; linarith), mem_ball_self (by linarith)⟩
    exact originalGauss_regular_sections_eqOn F n hU
      ((hbranch s hs).mono inter_subset_left) ((hbranch t ht).mono inter_subset_right)
      (fun a ha => (hregular s hs a ha.1).1) (fun a ha => (hregular t ht a ha.2).1)
      htu hAtT ⟨hsmall s hq.1, hsmall t hq.2⟩
  let E := originalGaussCutCollar S center r
  have hselect : ∀ q ∈ E, ∃ s ∈ S, q ∈ ball (center s) r := by
    intro q hq
    simpa only [E, originalGaussCutCollar, mem_iUnion, exists_prop] using hq
  let B : (Fin 2 → ℝ) → Fin 2 → ℝ :=
    fun q => if h : q ∈ E then branch (hselect q h).choose q else 0
  have hEqual (s) (hs : s ∈ S) : EqOn B (branch s) (ball (center s) r) := by
    intro q hq
    have h := hlift s hs hq
    have hchoice := (hselect q h).choose_spec
    exact (dif_pos h).trans (hagree _ s hchoice.1 hs ⟨hchoice.2, hq⟩)
  refine ⟨B, ?_, ?_, hEqual⟩
  · intro q hq
    obtain ⟨s, hs, hqs⟩ := hselect q hq
    have hlocal : B =ᶠ[𝓝 q] branch s :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hqs) fun u hu => hEqual s hs hu
    exact ((hbranch s hs).continuousAt
      (isOpen_ball.mem_nhds (hsmall s hqs))).congr hlocal.symm |>.continuousWithinAt
  · intro q hq
    obtain ⟨s, hs, hqs⟩ := hselect q hq
    rw [hEqual s hs hqs]
    exact hregular s hs q (hsmall s hqs)

theorem originalGauss_cut_collar_ball_subset {S : Set ℝ} {center : ℝ → Fin 2 → ℝ}
    {r : ℝ} {s : ℝ} (hs : s ∈ S) {a : Fin 2 → ℝ}
    (ha : dist a (center s) ≤ r / 4) :
    ball a (3 * r / 4) ⊆ originalGaussCutCollar S center r := by
  intro q hq
  apply mem_iUnion₂.mpr ⟨s, hs, ?_⟩
  change dist q (center s) < r
  have h := dist_triangle q a (center s)
  have h' := mem_ball.mp hq
  linarith

end PaperI
