import PaperILean.OriginalGaussCutSkeleton
import PaperILean.OriginalGaussBufferedCharts

/-! The two-dimensional root charts use the fiber interior of the actual
outer domain. Cut-only planar cells reduce to intervals or point graphs. -/
noncomputable section
namespace PaperI
open Set Metric Filter
open scoped Topology

theorem originalGauss_interior_outer_section_buffer
    {α J : Type*} {k : ℕ} (F : CoefficientSpace k) (n : ℕ)
    (charts : J → Set ((α ⊕ Fin 2) → ℝ)) (p : α → ℝ) (j : J)
    (a w : OriginalGaussPlane) (outer : OriginalGaussPlane → OriginalGaussPlane → Prop)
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
      C.domain = interior {q | q ∈ projectionFiber (charts j) p ∧ outer q (branch q)} ∧
      C.root = branch ∧ C.Eligible a w (r/4) := by
  let W := {q | q ∈ projectionFiber (charts j) p ∧ outer q (branch q)}
  let E := interior W
  have hsub : E ⊆ projectionFiber (charts j) p := fun _ h => (interior_subset h).1
  have hfar' := originalGauss_far_from_cut_inside_chart charts p j a r hr ha hfar
  have hBall := (originalGauss_interior_chart_same_root F n outer (projectionFiber (charts j) p)
    branch b a w (r/4) (5*r) (by positivity) (by linarith) (hfar'.trans interior_subset)
    hb hbranch hreg hw).2
  have he : ball a (r/4) ⊆ E :=
    interior_maximal (fun q hq => ⟨interior_subset (hBall hq).1,(hBall hq).2⟩) isOpen_ball
  let C : OriginalGaussBufferedChart F n outer := ⟨E,branch,isOpen_interior,hbranch.mono hsub,
    fun q hq => ⟨hreg q (hsub hq),(interior_subset hq).2⟩,hbound.subset (image_mono hsub)⟩
  exact ⟨C,rfl,rfl,he,hw⟩

theorem originalGauss_scalarCell_ordConnected {S : Set ℝ} (hS : IsScalarCylindricalCell S) :
    OrdConnected S := by
  rcases hS with ⟨a,rfl⟩ | ⟨a,b,_,rfl⟩ | ⟨a,rfl⟩ | ⟨b,rfl⟩ | rfl <;> infer_instance

private theorem gaussScalarCell_open_or_point {S : Set ℝ} (hS : IsScalarCylindricalCell S) :
    IsOpen S ∨ ∃ a, S = {a} := by
  rcases hS with ⟨a,rfl⟩ | ⟨a,b,_,rfl⟩ | ⟨a,rfl⟩ | ⟨b,rfl⟩ | rfl
  · exact Or.inr ⟨a,rfl⟩
  · exact Or.inl isOpen_Ioo
  · exact Or.inl isOpen_Ioi
  · exact Or.inl isOpen_Iio
  · exact Or.inl isOpen_univ

theorem originalGauss_cut_cell_graph {S : Set OriginalGaussPlane}
    (hS : IsPlanarCylindricalCell S) (hThin : interior S = ∅) :
    ∃ (i : Fin 2) (I : Set ℝ) (center : ℝ → OriginalGaussPlane),
      OrdConnected I ∧ ContinuousOn center I ∧ (∀ t ∈ I, center t i = t) ∧ S = center '' I := by
  obtain ⟨B,hB,hg | hlohi | hlo | hhi | hall⟩ := hS
  · obtain ⟨f,hf,rfl⟩ := hg
    have hh : ContinuousOn (fun t : ℝ => (![f t,t] : OriginalGaussPlane)) B := by
      apply continuousOn_pi.mpr
      intro j
      fin_cases j
      · exact hf
      · exact continuous_id.continuousOn
    refine ⟨1,B,fun t => ![f t,t],originalGauss_scalarCell_ordConnected hB,hh,
      fun _ _ => rfl,?_⟩
    ext x
    constructor
    · rintro ⟨hx,hf'⟩
      refine ⟨x 1,hx,?_⟩
      ext j
      fin_cases j
      · exact hf'.symm
      · rfl
    · rintro ⟨t,ht,rfl⟩
      exact ⟨ht,rfl⟩
  all_goals
    rcases gaussScalarCell_open_or_point hB with hOpen|⟨t,ht⟩
  · obtain ⟨l,u,hl,hu,hlu,rfl⟩ := hlohi
    obtain ⟨t,ht⟩ : B.Nonempty := by
      rcases hB with ⟨t,rfl⟩ | ⟨a,b,hab,rfl⟩ | ⟨a,rfl⟩ | ⟨b,rfl⟩ | rfl
      · exact ⟨t,rfl⟩
      · exact ⟨(a+b)/2,by constructor <;> linarith⟩
      · exact ⟨a+1,by simp⟩
      · exact ⟨b-1,by simp⟩
      · exact ⟨0,mem_univ _⟩
    let c : OriginalGaussPlane := ![(l t+u t)/2,t]
    have ht' : c 1 ∈ B := ht
    have h1 : ContinuousAt (fun x : OriginalGaussPlane => x 1) c := (continuous_apply 1).continuousAt
    have hl' : ContinuousAt (fun x : OriginalGaussPlane => l (x 1)) c :=
      (hl.continuousAt (hOpen.mem_nhds ht')).comp (f := fun x : OriginalGaussPlane => x 1) h1
    have hu' : ContinuousAt (fun x : OriginalGaussPlane => u (x 1)) c :=
      (hu.continuousAt (hOpen.mem_nhds ht')).comp (f := fun x : OriginalGaussPlane => x 1) h1
    have h0 := (continuous_apply 0).continuousAt (x := c)
    have hdim : {x : OriginalGaussPlane | x 1 ∈ B ∧ l (x 1) < x 0 ∧ x 0 < u (x 1)} ∈ nhds c := by
      exact inter_mem (h1.preimage_mem_nhds (hOpen.mem_nhds ht'))
        ((hl'.eventually_lt h0 (by change l t < (l t+u t)/2; linarith [hlu t ht])).and
         (h0.eventually_lt hu' (by change (l t+u t)/2 < u t; linarith [hlu t ht])))
    have hi : c ∈ interior {x : OriginalGaussPlane | x 1 ∈ B ∧ l (x 1) < x 0 ∧ x 0 < u (x 1)} :=
      mem_interior_iff_mem_nhds.mpr hdim
    rw [hThin] at hi
    exact False.elim hi
  · obtain ⟨l,u,_,_,_,rfl⟩ := hlohi
    rw [ht]
    let center : ℝ → OriginalGaussPlane := fun s => ![s,t]
    refine ⟨0,Ioo (l t) (u t),center,inferInstance,?_,fun _ _ => rfl,?_⟩
    · have h : Continuous center := by
        apply continuous_pi
        intro j
        fin_cases j
        · exact continuous_id
        · exact continuous_const
      exact h.continuousOn
    · ext q
      simp only [mem_setOf_eq,mem_singleton_iff,mem_image]
      constructor
      · rintro ⟨h,hl,hu⟩
        refine ⟨q 0,⟨by simpa only [h] using hl,by simpa only [h] using hu⟩,?_⟩
        ext j
        fin_cases j
        · rfl
        · exact h.symm
      · rintro ⟨s,hs,rfl⟩
        exact ⟨rfl,hs.1,hs.2⟩
  · obtain ⟨l,hl,rfl⟩ := hlo
    obtain ⟨t,ht⟩ : B.Nonempty := by
      rcases hB with ⟨t,rfl⟩ | ⟨a,b,hab,rfl⟩ | ⟨a,rfl⟩ | ⟨b,rfl⟩ | rfl
      · exact ⟨t,rfl⟩
      · exact ⟨(a+b)/2,by constructor <;> linarith⟩
      · exact ⟨a+1,by simp⟩
      · exact ⟨b-1,by simp⟩
      · exact ⟨0,mem_univ _⟩
    let c : OriginalGaussPlane := ![l t+1,t]
    have h1 : ContinuousAt (fun x : OriginalGaussPlane => x 1) c := (continuous_apply 1).continuousAt
    have ht' : c 1 ∈ B := ht
    have hl' : ContinuousAt (fun x : OriginalGaussPlane => l (x 1)) c :=
      (hl.continuousAt (hOpen.mem_nhds ht')).comp (f := fun x : OriginalGaussPlane => x 1) h1
    have hfree : l (c 1)<c 0 := by change l t<l t+1; linarith
    have hd := inter_mem (h1.preimage_mem_nhds (hOpen.mem_nhds ht'))
      (hl'.eventually_lt (continuous_apply 0).continuousAt hfree)
    have hi : c ∈ interior {x : OriginalGaussPlane | x 1 ∈ B ∧ l (x 1) < x 0} :=
      mem_interior_iff_mem_nhds.mpr hd
    rw [hThin] at hi
    exact False.elim hi
  · obtain ⟨l,_,rfl⟩ := hlo
    rw [ht]
    let center : ℝ → OriginalGaussPlane := fun s => ![s,t]
    refine ⟨0,Ioi (l t),center,inferInstance,?_,fun _ _ => rfl,?_⟩
    · apply Continuous.continuousOn
      apply continuous_pi
      intro j
      fin_cases j
      · exact continuous_id
      · exact continuous_const
    · ext q
      simp only [mem_setOf_eq,mem_singleton_iff,mem_image]
      constructor
      · rintro ⟨h,hl⟩
        refine ⟨q 0,by simpa only [mem_Ioi,h] using hl,?_⟩
        ext j
        fin_cases j
        · rfl
        · exact h.symm
      · rintro ⟨s,hs,rfl⟩
        exact ⟨rfl,hs⟩
  · obtain ⟨u,hu,rfl⟩ := hhi
    obtain ⟨t,ht⟩ : B.Nonempty := by
      rcases hB with ⟨t,rfl⟩ | ⟨a,b,hab,rfl⟩ | ⟨a,rfl⟩ | ⟨b,rfl⟩ | rfl
      · exact ⟨t,rfl⟩
      · exact ⟨(a+b)/2,by constructor <;> linarith⟩
      · exact ⟨a+1,by simp⟩
      · exact ⟨b-1,by simp⟩
      · exact ⟨0,mem_univ _⟩
    let c : OriginalGaussPlane := ![u t-1,t]
    have h1 : ContinuousAt (fun x : OriginalGaussPlane => x 1) c := (continuous_apply 1).continuousAt
    have ht' : c 1 ∈ B := ht
    have hu' : ContinuousAt (fun x : OriginalGaussPlane => u (x 1)) c :=
      (hu.continuousAt (hOpen.mem_nhds ht')).comp (f := fun x : OriginalGaussPlane => x 1) h1
    have hfree : c 0<u (c 1) := by change u t-1<u t; linarith
    have hd := inter_mem (h1.preimage_mem_nhds (hOpen.mem_nhds ht'))
      ((continuous_apply 0).continuousAt.eventually_lt hu' hfree)
    have hi : c ∈ interior {x : OriginalGaussPlane | x 1 ∈ B ∧ x 0 < u (x 1)} :=
      mem_interior_iff_mem_nhds.mpr hd
    rw [hThin] at hi
    exact False.elim hi
  · obtain ⟨u,_,rfl⟩ := hhi
    rw [ht]
    let center : ℝ → OriginalGaussPlane := fun s => ![s,t]
    refine ⟨0,Iio (u t),center,inferInstance,?_,fun _ _ => rfl,?_⟩
    · apply Continuous.continuousOn
      apply continuous_pi
      intro j
      fin_cases j
      · exact continuous_id
      · exact continuous_const
    · ext q
      simp only [mem_setOf_eq,mem_singleton_iff,mem_image]
      constructor
      · rintro ⟨h,hu⟩
        refine ⟨q 0,by simpa only [mem_Iio,h] using hu,?_⟩
        ext j
        fin_cases j
        · rfl
        · exact h.symm
      · rintro ⟨s,hs,rfl⟩
        exact ⟨rfl,hs⟩
  · subst S
    obtain ⟨t,ht⟩ : B.Nonempty := by
      rcases hB with ⟨t,rfl⟩ | ⟨a,b,hab,rfl⟩ | ⟨a,rfl⟩ | ⟨b,rfl⟩ | rfl
      · exact ⟨t,rfl⟩
      · exact ⟨(a+b)/2,by constructor <;> linarith⟩
      · exact ⟨a+1,by simp⟩
      · exact ⟨b-1,by simp⟩
      · exact ⟨0,mem_univ _⟩
    have ho : IsOpen {x : OriginalGaussPlane | x 1 ∈ B} := hOpen.preimage (continuous_apply 1)
    rw [ho.interior_eq] at hThin
    have hx : (![0,t] : OriginalGaussPlane) ∈ ({x | x 1 ∈ B} : Set OriginalGaussPlane) := ht
    rw [hThin] at hx
    exact False.elim hx
  · subst S
    rw [ht]
    let center : ℝ → OriginalGaussPlane := fun s => ![s,t]
    refine ⟨0,univ,center,inferInstance,?_,fun _ _ => rfl,?_⟩
    · apply Continuous.continuousOn
      apply continuous_pi
      intro j
      fin_cases j
      · exact continuous_id
      · exact continuous_const
    · ext q
      simp only [mem_setOf_eq,mem_singleton_iff,mem_image,mem_univ,true_and]
      constructor
      · intro h
        refine ⟨q 0,?_⟩
        ext j
        fin_cases j
        · rfl
        · exact h.symm
      · rintro ⟨s,rfl⟩
        rfl

end PaperI
