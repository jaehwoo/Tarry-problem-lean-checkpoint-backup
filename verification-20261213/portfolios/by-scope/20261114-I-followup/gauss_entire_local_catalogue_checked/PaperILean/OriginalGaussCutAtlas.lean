import PaperILean.OriginalGaussCollarLabelTransport
import PaperILean.OriginalGaussAnchoredContinuation

/-! Same-sheet gluing for the actual coordinate-monotone artificial cuts.
Their slopes need not be bounded. A transported cut root inherits a
full-parent ball from the original near-cut lift. -/
noncomputable section
namespace PaperI
open Set Filter Metric
open scoped Topology

theorem originalGauss_monotone_cut_subarc_stays_near
    {S : Set ℝ} (hS : OrdConnected S) (center : ℝ → Fin 2 → ℝ)
    (hm : ∀ i, MonotoneOn (fun t => center t i) S ∨ AntitoneOn (fun t => center t i) S)
    {s t v : ℝ} (hs : s ∈ S) (ht : t ∈ S) (hv : v ∈ uIcc s t) :
    dist (center v) (center s) ≤ dist (center t) (center s) := by
  have hvS := hS.uIcc_subset hs ht hv
  apply (dist_pi_le_iff dist_nonneg).2
  intro i
  have hsub : |center v i-center s i| ≤ |center t i-center s i| := by
    rcases le_total s t with hst|hts
    · have hv' : v ∈ Icc s t := by simpa only [uIcc_of_le hst] using hv
      rcases hm i with hi|hi
      · have ha := hi hs hvS hv'.1
        have hb := hi hvS ht hv'.2
        rw [abs_of_nonneg (sub_nonneg.mpr ha),abs_of_nonneg (sub_nonneg.mpr (ha.trans hb))]
        linarith
      · have ha := hi hs hvS hv'.1
        have hb := hi hvS ht hv'.2
        rw [abs_of_nonpos (sub_nonpos.mpr ha),abs_of_nonpos (sub_nonpos.mpr (hb.trans ha))]
        linarith
    · have hv' : v ∈ Icc t s := by simpa only [uIcc_of_ge hts] using hv
      rcases hm i with hi|hi
      · have ha := hi ht hvS hv'.1
        have hb := hi hvS hs hv'.2
        rw [abs_of_nonpos (sub_nonpos.mpr hb),abs_of_nonpos (sub_nonpos.mpr (ha.trans hb))]
        linarith
      · have ha := hi ht hvS hv'.1
        have hb := hi hvS hs hv'.2
        rw [abs_of_nonneg (sub_nonneg.mpr hb),abs_of_nonneg (sub_nonneg.mpr (hb.trans ha))]
        linarith
  exact (by simpa only [Real.dist_eq] using hsub :
    dist (center v i) (center s i) ≤ dist (center t i) (center s i)).trans
      (dist_le_pi_dist (center t) (center s) i)

theorem originalGauss_transported_cut_inherits_ball {k : ℕ}
    (F : CoefficientSpace k) (n : ℕ) (A : OriginalGaussPlane → OriginalGaussPlane → Prop)
    (a w s : OriginalGaussPlane) (r : ℝ) (hr : 0 < r) (hnear : dist a s ≤ r/4)
    (b : OriginalGaussPlane → OriginalGaussPlane)
    (hb : ContinuousOn b (ball a (5*r))) (hat : b a = w)
    (hreg : ∀ q ∈ ball a (5*r),
      b q ∈ originalGaussRegularRootSet F n (q 0) (q 1) ∧ A q (b q)) :
    a ∈ ball s (4*r) ∧
      ContinuousOn b (ball s (4*r)) ∧ b a = w ∧
      ∀ q ∈ ball s (4*r), b q ∈ originalGaussRegularRootSet F n (q 0) (q 1) ∧ A q (b q) := by
  have hsub : ball s (4*r) ⊆ ball a (5*r) := by
    intro q hq
    apply mem_ball.mpr
    have hq' := mem_ball.mp hq
    have ht := dist_triangle q s a
    rw [dist_comm s a] at ht
    linarith
  exact ⟨mem_ball.mpr (by linarith),hb.mono hsub,hat,fun _ hq => hreg _ (hsub hq)⟩

/-- When a cut lift is witnessed through any original nearby inner lift,
the resulting narrow collar carries that same actual regular branch on
the original near-cut label. Sections associated with different cut
witnesses may be different away from a connected overlap. -/
theorem originalGauss_lift_monotone_cut_collar {k : ℕ} (F : CoefficientSpace k) (n : ℕ)
    {S : Set ℝ} (hS : OrdConnected S)
    (i : Fin 2) (center : ℝ → OriginalGaussPlane)
    (hcoord : ∀ s ∈ S, center s i = s) (hc : ContinuousOn center S)
    (hm : ∀ j, MonotoneOn (fun t => center t j) S ∨ AntitoneOn (fun t => center t j) S)
    (r : ℝ) (hr : 0 < r) (root : ℝ → OriginalGaussPlane)
    (hroot : ContinuousOn root S)
    (A : OriginalGaussPlane → OriginalGaussPlane → Prop)
    (branch : ℝ → OriginalGaussPlane → OriginalGaussPlane)
    (hbranch : ∀ s ∈ S, ContinuousOn (branch s) (ball (center s) (4*r)))
    (hanchor : ∀ s ∈ S, branch s (center s) = root s)
    (hregular : ∀ s ∈ S, ∀ q ∈ ball (center s) (4*r),
      branch s q ∈ originalGaussRegularRootSet F n (q 0) (q 1) ∧ A q (branch s q)) :
    ∃ B : OriginalGaussPlane → OriginalGaussPlane,
      ContinuousOn B (originalGaussCutCollar S center r) ∧
      (∀ q ∈ originalGaussCutCollar S center r,
        B q ∈ originalGaussRegularRootSet F n (q 0) (q 1) ∧ A q (B q)) ∧
      (∀ s ∈ S, EqOn B (branch s) (ball (center s) r)) ∧
      ∀ s ∈ S, ∀ a : OriginalGaussPlane, dist a (center s) ≤ r/4 →
        ∀ b : OriginalGaussPlane → OriginalGaussPlane, ContinuousOn b (ball a (5*r)) →
        (∀ q ∈ ball a (5*r), b q ∈ originalGaussRegularRootSet F n (q 0) (q 1)) →
        b (center s) = root s →
        B a = b a ∧ ball a (3*r/4) ⊆ originalGaussCutCollar S center r := by
  classical
  have hlift (s) (hs : s ∈ S) : ball (center s) r ⊆ originalGaussCutCollar S center r :=
    subset_iUnion₂_of_subset s hs (Subset.rfl)
  have hsmall (s) : ball (center s) r ⊆ ball (center s) (4*r) := ball_subset_ball (by linarith)
  have hrootReg (t) (ht : t ∈ S) :
      root t ∈ originalGaussRegularRootSet F n (center t 0) (center t 1) := by
    rw [← hanchor t ht]
    exact (hregular t ht _ (mem_ball_self (by linarith))).1
  have hagree (s t) (hs : s ∈ S) (ht : t ∈ S) :
      EqOn (branch s) (branch t) (ball (center s) r ∩ ball (center t) r) := by
    intro q hq
    have hd : dist (center t) (center s) < 2*r := by
      have hh := dist_triangle_right (center t) (center s) q
      rw [dist_comm (center t) q,dist_comm (center s) q] at hh
      linarith only [hh,mem_ball.mp hq.1,mem_ball.mp hq.2]
    have hinter := hS.uIcc_subset hs ht
    have hnear : ∀ v ∈ uIcc s t, center v ∈ ball (center s) (4*r) := by
      intro v hv
      exact mem_ball.mpr ((originalGauss_monotone_cut_subarc_stays_near hS center hm hs ht hv).trans_lt
        (hd.trans (by linarith)))
    have hConnect : IsPreconnected (center '' uIcc s t) :=
      (convex_uIcc s t).isPreconnected.image center (hc.mono hinter)
    have himage : center '' uIcc s t ⊆ ball (center s) (4*r) := image_subset_iff.mpr hnear
    let transported : OriginalGaussPlane → OriginalGaussPlane := fun v => root (v i)
    have htransported : ContinuousOn transported (center '' uIcc s t) := by
      apply hroot.comp (continuous_apply i).continuousOn
      rintro _ ⟨v,hv,rfl⟩
      change center v i ∈ S
      rw [hcoord v (hinter hv)]
      exact hinter hv
    have htransportedRegular : ∀ v ∈ center '' uIcc s t,
        transported v ∈ originalGaussRegularRootSet F n (v 0) (v 1) := by
      rintro _ ⟨v,hv,rfl⟩
      simpa only [transported,hcoord v (hinter hv)] using hrootReg v (hinter hv)
    have hAtT : branch s (center t) = branch t (center t) := by
      rw [hanchor t ht]
      have hEq := originalGauss_regular_sections_eqOn F n hConnect
        ((hbranch s hs).mono himage) htransported
        (fun v hv => (hregular s hs v (himage hv)).1) htransportedRegular
        (a := center s) ⟨s,left_mem_uIcc,rfl⟩
        (by simpa only [transported,hcoord s hs] using hanchor s hs)
        ⟨t,right_mem_uIcc,rfl⟩
      simpa only [transported,hcoord t ht] using hEq
    let U := ball (center s) (4*r) ∩ ball (center t) (4*r)
    have hU : IsPreconnected U := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    have htu : center t ∈ U := ⟨mem_ball.mpr (hd.trans (by linarith)),mem_ball_self (by linarith)⟩
    exact originalGauss_regular_sections_eqOn F n hU
      ((hbranch s hs).mono inter_subset_left) ((hbranch t ht).mono inter_subset_right)
      (fun a ha => (hregular s hs a ha.1).1) (fun a ha => (hregular t ht a ha.2).1)
      htu hAtT ⟨hsmall s hq.1,hsmall t hq.2⟩
  let E := originalGaussCutCollar S center r
  have hselect : ∀ q ∈ E, ∃ s ∈ S, q ∈ ball (center s) r := by
    intro q hq
    simpa only [E,originalGaussCutCollar,mem_iUnion,exists_prop] using hq
  let B : OriginalGaussPlane → OriginalGaussPlane := fun q =>
    if h : q ∈ E then branch (hselect q h).choose q else 0
  have hEqual (s) (hs : s ∈ S) : EqOn B (branch s) (ball (center s) r) := by
    intro q hq
    have h := hlift s hs hq
    have hchoice := (hselect q h).choose_spec
    exact (dif_pos h).trans (hagree _ s hchoice.1 hs ⟨hchoice.2,hq⟩)
  have hBc : ContinuousOn B E := by
    intro q hq
    obtain ⟨s,hs,hqs⟩ := hselect q hq
    have hlocal : B =ᶠ[𝓝 q] branch s :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hqs) fun u hu => hEqual s hs hu
    exact ((hbranch s hs).continuousAt
      (isOpen_ball.mem_nhds (hsmall s hqs))).congr hlocal.symm |>.continuousWithinAt
  have hBreg : ∀ q ∈ E, B q ∈ originalGaussRegularRootSet F n (q 0) (q 1) ∧ A q (B q) := by
    intro q hq
    obtain ⟨s,hs,hqs⟩ := hselect q hq
    rw [hEqual s hs hqs]
    exact hregular s hs q (hsmall s hqs)
  refine ⟨B,hBc,hBreg,hEqual,?_⟩
  intro s hs a ha b hb hreg hmatch
  have hsub : ball a (2*r) ⊆ ball a (5*r) := ball_subset_ball (by linarith)
  have hcut : B (center s) = b (center s) :=
    (hEqual s hs (mem_ball_self hr)).trans ((hanchor s hs).trans hmatch.symm)
  exact (originalGauss_cut_label_retained F hr hs ha B b hBc (fun q hq => (hBreg q hq).1)
    (hb.mono hsub) (fun q hq => hreg q (hsub hq)) hcut).2

end PaperI
