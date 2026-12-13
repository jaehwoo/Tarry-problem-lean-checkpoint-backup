import PaperILean.OriginalGaussRQMonotoneInput

/-! Fixed monotone cut tags in the original parameter space. The exact endpoint
pair is quantified away, so it is never chosen separately for a label. -/
noncomputable section
namespace PaperI
open Set FirstOrder
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

abbrev GaussEndpointLift (α : Type) := OriginalGaussCutVariables (α ⊕ Fin 2)

private def gaussExtendedCutIndex (α : Type) : OriginalGaussCutVariables α → GaussEndpointLift α :=
  Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr)) Sum.inr

def gaussExtendedCut {α : Type} (P : Set ((α ⊕ Fin 2) → ℝ)) (S : Set (OriginalGaussCutVariables α → ℝ)) :
    Set (GaussEndpointLift α → ℝ) :=
  {x | x ∘ Sum.inl ∘ Sum.inl ∈ P ∧ x ∘ gaussExtendedCutIndex α ∈ S}

private theorem gauss_extendedCut_definable {α : Type} [Finite α]
    {P : Set ((α ⊕ Fin 2) → ℝ)} {S : Set (OriginalGaussCutVariables α → ℝ)}
    (hP : (univ : Set ℝ).Definable Language.ring P) (hS : (univ : Set ℝ).Definable Language.ring S) :
    (univ : Set ℝ).Definable Language.ring (gaussExtendedCut P S) :=
  (hP.preimage_comp (Sum.inl ∘ Sum.inl)).inter (hS.preimage_comp (gaussExtendedCutIndex α))

private def gaussForgetAxisWitness {α : Type} (x : OriginalGaussCutVariables α → ℝ) (ab : Fin 2 → ℝ) :
    GaussEndpointLift α → ℝ :=
  Sum.elim (Sum.elim (Sum.elim (x ∘ Sum.inl ∘ Sum.inl) ab) (x ∘ Sum.inl ∘ Sum.inr)) (x ∘ Sum.inr)

def gaussForgetAxisEndpoints {α : Type} (S : Set (GaussEndpointLift α → ℝ)) :
    Set (OriginalGaussCutVariables α → ℝ) :=
  {x | ∃ ab, gaussForgetAxisWitness x ab ∈ S}

private theorem gauss_forgetAxisEndpoints_definable {α : Type} [Finite α] {S : Set (GaussEndpointLift α → ℝ)}
    (hS : (univ : Set ℝ).Definable Language.ring S) :
    (univ : Set ℝ).Definable Language.ring (gaussForgetAxisEndpoints S) := by
  let j : GaussEndpointLift α → OriginalGaussCutVariables α ⊕ Fin 2 := Sum.elim
    (Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inl ∘ Sum.inr))
    (Sum.inl ∘ Sum.inr)
  have H (x : OriginalGaussCutVariables α → ℝ) (ab : Fin 2 → ℝ) :
      Sum.elim x ab ∘ j = gaussForgetAxisWitness x ab := by
    ext i
    rcases i with ((i|i)|i)|i <;> rfl
  simpa only [gaussForgetAxisEndpoints,Set.mem_preimage,H] using realDefinable_exists (hS.preimage_comp j)

private theorem gauss_axisBounds_same {α : Type} (D : Set ((α ⊕ Unit) → ℝ)) (p : α → ℝ) (ab cd : Fin 2 → ℝ)
    (hab : Sum.elim p ab ∈ originalGaussOpenCutModel D) (hcd : Sum.elim p cd ∈ originalGaussOpenCutModel D) :
    ab = cd := by
  have h1 : ab 0 < ab 1 := hab.1
  have h2 : cd 0 < cd 1 := hcd.1
  have h : Ioo (ab 0) (ab 1) = Ioo (cd 0) (cd 1) := hab.2.symm.trans hcd.2
  ext i
  fin_cases i
  · have e := congrArg sInf h
    rwa [csInf_Ioo h1,csInf_Ioo h2] at e
  · have e := congrArg sSup h
    rwa [csSup_Ioo h1,csSup_Ioo h2] at e

/-- The tags are finite joint formulas. At a valid phase every tag consists of
one monotone subinterval or point, with the lifted membership inherited from
its original single-valued section. -/
theorem published_gauss_directed_monotone_tags {α : Type} [Finite α]
    (support : Set ((α ⊕ Fin 2) → ℝ)) (S : Set (OriginalGaussCutVariables α → ℝ)) (d : Fin 2)
    (hCAD : PublishedCylindricalInitialBandDecomposition) (hCell : PublishedFiniteConnectedCover)
    (hHardt : PublishedSemialgebraicHardtTriviality) (hQE : PublishedRealSemialgebraicity)
    (hMono : PublishedOneVariableMonotonicity)
    (hSupport : (univ : Set ℝ).Definable Language.ring support)
    (hS : (univ : Set ℝ).Definable Language.ring S)
    (hproj : ∀ (p : α → ℝ) (a w : OriginalGaussPlane), Sum.elim (Sum.elim p a) w ∈ S → Sum.elim p a ∈ support)
    (hLift : ∀ (p : α → ℝ) (a : OriginalGaussPlane), Sum.elim p a ∈ support → ∃ w, Sum.elim (Sum.elim p a) w ∈ S)
    (hShape : ∀ p, projectionFiber support p = ∅ ∨ GaussDirectedCutGraph d (projectionFiber support p)) :
    ∃ J : ℕ, ∃ tag : Fin J → Set (OriginalGaussCutVariables α → ℝ),
      (∀ j, (univ : Set ℝ).Definable Language.ring (tag j)) ∧
      (∀ x, x ∈ S ↔ ∃ j, x ∈ tag j) ∧
      ∀ j p, ∃ I : Set ℝ, ∃ center : ℝ → OriginalGaussPlane,
        OrdConnected I ∧ ContinuousOn center I ∧ (∀ t ∈ I, center t d = t) ∧
        (∀ i, MonotoneOn (fun t => center t i) I ∨ AntitoneOn (fun t => center t i) I) ∧
        ∀ a, (∃ w : OriginalGaussPlane, Sum.elim (Sum.elim p a) w ∈ tag j) ↔ a ∈ center '' I := by
  let P := originalGaussOpenCutModel (originalGaussLongitudinalProjection support d)
  let G := gaussCutAxisGraph support d
  let E := gaussExtendedCut P S
  have hP := originalGaussOpenCutModel_definable (originalGaussLongitudinalProjection_definable d hSupport)
  have hG := gauss_cutAxisGraph_definable hSupport d
  have hE := gauss_extendedCut_definable hP hS
  have hData := gauss_cut_axisData support d hShape
  have hIn : ∀ x ∈ E, (x ∘ Sum.inl ∘ Sum.inl) ∈ P ∧
      x (.inl (.inr d)) ∈ Ioo (x (.inl (.inl (.inr 0)))) (x (.inl (.inl (.inr 1)))) := by
    intro x hx
    refine ⟨hx.1,?_⟩
    let p := x ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl
    let a := x ∘ Sum.inl ∘ Sum.inr
    let w := x ∘ Sum.inr
    have he : x ∘ gaussExtendedCutIndex α = Sum.elim (Sum.elim p a) w := by
      ext i
      rcases i with (i|i)|i <;> rfl
    have hs : Sum.elim p a ∈ support := hproj p a w (he ▸ hx.2)
    have hc : a d ∈ scalarProjectionFiber (originalGaussLongitudinalProjection support d) p := by
      rw [originalGauss_cut_model_actual_projection]
      exact ⟨a,hs,rfl⟩
    exact hx.1.2 ▸ hc
  obtain ⟨C,hTag,hCover⟩ := published_originalGauss_lifted_graph_tag_cover (P := P) (S := E) (G := G) d
    hCAD hCell hHardt hQE hMono (hQE.finite_sign_description _ hP) (hQE.finite_sign_description _ hE) hG hData hIn
  let tag (j : Fin C.count) := gaussForgetAxisEndpoints (originalGaussTaggedGraph E d (C.domain j) (C.sectionMap j))
  have hWitness (p : α → ℝ) (a w : OriginalGaussPlane) (ab : Fin 2 → ℝ) :
      gaussForgetAxisWitness (Sum.elim (Sum.elim p a) w) ab = Sum.elim (Sum.elim (Sum.elim p ab) a) w := rfl
  have hDrop (p : α → ℝ) (a w : OriginalGaussPlane) (ab : Fin 2 → ℝ) :
      (Sum.elim (Sum.elim (Sum.elim p ab) a) w) ∘ gaussExtendedCutIndex α = Sum.elim (Sum.elim p a) w := by
    ext i
    rcases i with (i|i)|i <;> rfl
  have hBase (p : α → ℝ) (a w : OriginalGaussPlane) (ab : Fin 2 → ℝ) :
      (Sum.elim (Sum.elim (Sum.elim p ab) a) w) ∘ Sum.inl ∘ Sum.inl = Sum.elim p ab := rfl
  have hTagExact (j : Fin C.count) (p : α → ℝ) (a w : OriginalGaussPlane) :
      Sum.elim (Sum.elim p a) w ∈ tag j ↔
      ∃ ab, Sum.elim p ab ∈ P ∧ Sum.elim (Sum.elim p a) w ∈ S ∧ Sum.elim p ab ∈ C.domain j ∧
        (a d ∈ Ioo (C.sectionMap j (Sum.elim p ab) 0) (C.sectionMap j (Sum.elim p ab) 1) ∨
          (a d = C.sectionMap j (Sum.elim p ab) 0 ∧ a d = C.sectionMap j (Sum.elim p ab) 1)) := by
    simp only [tag,gaussForgetAxisEndpoints,mem_setOf_eq,hWitness,originalGaussTaggedGraph,
      gaussExtendedCut,E,hDrop,hBase,Sum.elim_inl,Sum.elim_inr,and_assoc]
  have hRepack (x : OriginalGaussCutVariables α → ℝ) :
      Sum.elim (Sum.elim (x ∘ Sum.inl ∘ Sum.inl) (x ∘ Sum.inl ∘ Sum.inr)) (x ∘ Sum.inr) = x := by
    ext i
    rcases i with (i|i)|i <;> rfl
  refine ⟨C.count,tag,fun j => gauss_forgetAxisEndpoints_definable (hasPolynomialSignDescription_definable (hTag j)),?_,?_⟩
  · intro x
    rw [← hRepack x]
    let p := x ∘ Sum.inl ∘ Sum.inl
    let a := x ∘ Sum.inl ∘ Sum.inr
    let w := x ∘ Sum.inr
    constructor
    · intro hx
      have ha : Sum.elim p a ∈ support := hproj p a w hx
      rcases hShape p with h0 | ⟨l,u,γ,hlu,hγ,hl,hS'⟩
      · exact False.elim (show a ∈ (∅ : Set OriginalGaussPlane) from h0 ▸ (show a ∈ projectionFiber support p from ha))
      · let ab : Fin 2 → ℝ := ![l,u]
        have hPmem : Sum.elim p ab ∈ P := ⟨hlu,gauss_cut_axis_unique_endpoints support d p hl hS'⟩
        have hx' : gaussForgetAxisWitness (Sum.elim (Sum.elim p a) w) ab ∈ E := by
          simp only [hWitness,E,gaussExtendedCut,mem_setOf_eq,hDrop,hBase]
          exact ⟨hPmem,hx⟩
        obtain ⟨j,hj⟩ := (hCover _).mp hx'
        exact ⟨j,ab,hj⟩
    · rintro ⟨j,hj⟩
      obtain ⟨ab,_,hx,_,_⟩ := (hTagExact j p a w).mp hj
      exact hx
  · intro j p
    let pi0 : ℝ → OriginalGaussPlane := fun _ => 0
    have hEmpty (hn : ∀ a w : OriginalGaussPlane, Sum.elim (Sum.elim p a) w ∉ tag j) :
        ∃ I : Set ℝ, ∃ γ : ℝ → OriginalGaussPlane,
          OrdConnected I ∧ ContinuousOn γ I ∧ (∀ t ∈ I, γ t d = t) ∧
          (∀ i, MonotoneOn (fun t => γ t i) I ∨ AntitoneOn (fun t => γ t i) I) ∧
          ∀ a, (∃ w : OriginalGaussPlane, Sum.elim (Sum.elim p a) w ∈ tag j) ↔ a ∈ γ '' I := by
      refine ⟨∅,pi0,inferInstance,continuousOn_empty _,by simp,fun _ => Or.inl (by simp [MonotoneOn]),?_⟩
      intro a
      simp only [image_empty,mem_empty_iff_false,iff_false,not_exists]
      exact hn a
    rcases hShape p with h0|⟨l,u,γ,hlu,hγ,hl,hS'⟩
    · apply hEmpty
      intro a w h
      have hs := hproj p a w ((hTagExact j p a w).mp h).choose_spec.2.1
      exact (show a ∈ (∅ : Set OriginalGaussPlane) from h0 ▸ (show a ∈ projectionFiber support p from hs))
    let ab : Fin 2 → ℝ := ![l,u]
    have hp : Sum.elim p ab ∈ P := ⟨hlu,gauss_cut_axis_unique_endpoints support d p hl hS'⟩
    by_cases hi : Sum.elim p ab ∈ C.domain j
    · let c := C.sectionMap j (Sum.elim p ab)
      have hcut := (C.cover _ hp c).mpr ⟨j,hi,rfl⟩
      have hpred : c 0 ∈ scalarProjectionFiber (originalGaussMonotoneCuts G) (Sum.elim p ab) ∧
          c 1 ∈ scalarProjectionFiber (originalGaussMonotoneCuts G) (Sum.elim p ab) ∧
          c 0 ≤ c 1 ∧ ∀ t ∈ Ioo (c 0) (c 1), t ∉ scalarProjectionFiber (originalGaussMonotoneCuts G) (Sum.elim p ab) := hcut
      let f : ℝ → ℝ := fun t => γ t (Fin.rev d)
      have hf : ContinuousOn f (Ioo l u) := (continuous_apply _).comp_continuousOn hγ
      have hfData : ∀ t ∈ Ioo l u, ∀ y, Sum.elim p ![t,y] ∈ G ↔ y = f t := by
        intro t ht y
        change gaussCutAxis d ![t,y] ∈ projectionFiber support p ↔ y = f t
        rw [hS']
        constructor
        · rintro ⟨v,hv,hvy⟩
          have he : v = t := by simpa only [hl v hv,gaussCutAxis_apply] using congrFun hvy d
          simpa only [he,gaussCutAxis_apply_rev] using (congrFun hvy (Fin.rev d)).symm
        · intro hy
          refine ⟨t,ht,?_⟩
          rw [hy]
          exact (gaussCutAxis_repack d (γ t)).symm.trans
            (congrArg (fun z => gaussCutAxis d ![z,(γ t) (Fin.rev d)]) (hl t ht))
      obtain ⟨_,hEvent⟩ := published_originalGauss_finite_monotone_events hCell hHardt hQE hMono hG
      have hv := hEvent p f l u hlu.le hf hfData
      obtain ⟨_,_,_,_,hbound,hmono⟩ := hv
      let I := (Ioo (c 0) (c 1) ∪ {x | x = c 0 ∧ x = c 1}) ∩ Ioo l u
      let β : ℝ → OriginalGaussPlane := fun t => if d = 0 then ![t,f t] else ![f t,t]
      obtain ⟨hI,hβ,hβd,hβMono⟩ := originalGauss_cut_pair_monotone_restriction f hf _ hbound hmono c
        hpred.1 hpred.2.1 hpred.2.2.2 d
      have hβγ (t : ℝ) (ht : t ∈ Ioo l u) : β t = γ t := by
        have he : β t = gaussCutAxis d ![t,f t] := by
          ext i
          fin_cases d <;> fin_cases i <;> rfl
        rw [he]
        exact (congrArg (fun z => gaussCutAxis d ![z,(γ t) (Fin.rev d)]) (hl t ht).symm).trans
          (gaussCutAxis_repack d (γ t))
      refine ⟨I,β,hI,hβ,fun t _ => hβd t,hβMono,?_⟩
      intro a
      constructor
      · rintro ⟨w,hw⟩
        obtain ⟨ab',hab',hS₀,hC₀,hI₀⟩ := (hTagExact j p a w).mp hw
        have he := gauss_axisBounds_same _ p ab' ab hab' hp
        rw [he] at hI₀
        have ha : a ∈ projectionFiber support p := hproj p a w hS₀
        rw [hS'] at ha
        obtain ⟨t,ht,rfl⟩ := ha
        rw [hl t ht] at hI₀
        exact ⟨t,⟨hI₀,ht⟩,hβγ t ht⟩
      · rintro ⟨t,ht,rfl⟩
        have ht₀ : t ∈ Ioo l u := ht.2
        have ha : β t ∈ projectionFiber support p := by rw [hβγ t ht₀,hS']; exact ⟨t,ht₀,rfl⟩
        obtain ⟨w,hw⟩ := hLift p (β t) ha
        have htd : β t d = t := hβd t
        exact ⟨w,(hTagExact j p (β t) w).mpr ⟨ab,hp,hw,hi,by rw [htd]; exact ht.1⟩⟩
    · apply hEmpty
      intro a w h
      obtain ⟨ab',hab',_,hi',_⟩ := (hTagExact j p a w).mp h
      exact hi (gauss_axisBounds_same _ p ab' ab hab' hp ▸ hi')

end PaperI
