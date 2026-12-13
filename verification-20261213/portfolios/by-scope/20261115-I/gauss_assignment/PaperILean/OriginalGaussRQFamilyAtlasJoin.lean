import PaperILean.OriginalGaussRQFamilyInterior

/-! Fixed-format cut and off-cut chart join for the whole comparator family. -/
noncomputable section
namespace PaperI
open Set FirstOrder Metric
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

private def gaussFamilyJoinCutChartIndex (k : ℕ) : OriginalGaussCutParameters (GaussCutPhaseParam k) ⊕ Fin 2 →
    GaussCutPhaseParam k ⊕ Fin 2 :=
  Sum.elim (Sum.elim Sum.inl (fun _ => .inl (gaussCutSQ k 0))) Sum.inr

private def gaussFamilyJoinInteriorIndex (k : ℕ) : OriginalGaussCutVariables (GaussCutPhaseParam k) → GaussCutWitnessCoords k :=
  Sum.elim (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr ∘ Sum.inl)) (Sum.inr ∘ Sum.inr ∘ Sum.inr)

private theorem gauss_family_interiorIndex_specialize {k : ℕ} (p : GaussCutPhaseParam k → ℝ)
    (J : CoefficientSpace k) (g : Fin 6 → ℝ) (a w : OriginalGaussPlane) :
    Sum.elim p (Sum.elim (Sum.elim J g) (Sum.elim a w)) ∘ gaussFamilyJoinInteriorIndex k =
      Sum.elim (Sum.elim p a) w := by
  ext i
  rcases i with (i|i)|i <;> rfl

private theorem gauss_family_cutIndex_specialize {k : ℕ} (p : GaussCutPhaseParam k → ℝ)
    (a : OriginalGaussPlane) :
    Sum.elim p a ∘ gaussFamilyJoinCutChartIndex k = Sum.elim (Sum.elim p (fun _ => p (gaussCutSQ k 0))) a := by
  ext i
  rcases i with (i|i)|i <;> rfl

theorem gauss_family_buffered_atlas_of_exact_cut_catalogue {k m J : ℕ}
    (family : GaussRQModelFamily k) (hModels : (univ : Set ℝ).Definable Language.ring family)
    (C : CylindricalFiniteGraphCover 2 (gaussBoundedCarrier k) (gaussActualTargetRegular k (m-1)))
    (D : CylindricalFiniteGraphCover 2 (originalGaussCutSkeleton C.domain)
      (gaussFamilyRelevantCut k (m-1) (originalGaussCutSkeleton C.domain) family))
    (tags : Fin J → GaussMonotoneLiftTag D)
    (hCov : ∀ p a w, w ∈ projectionFiber (gaussFamilyRelevantCut k (m-1)
      (originalGaussCutSkeleton C.domain) family) (Sum.elim p a) →
      ∃ i, Sum.elim (Sum.elim p a) w ∈ (tags i).graph) :
    ∃ tag : Fin C.count ⊕ Fin J → GaussJointBufferedTag k,
      ∀ (F : CoefficientSpace k) (q : PhysicalSpace) (B : PositiveFrame) (s : OriginalGaussWindowBounds)
        (d : Fin 3 → ℝ) (r R ρ T : ℝ), (∀ i, 0 < d i) → 0 < r → 5*r ≤ R → 0 ≤ ρ →
      let p := gaussCutPhaseParams F q B s d r R ρ T
      let cuts := projectionFiber (originalGaussCutSkeleton C.domain) p
      let models := gaussModelsAt family p
      let inner := gaussOriginalInner F (m-1) q B d s models
      let outer := gaussOriginalOuter F (m-1) q B d s models
      (∀ a w, w ∈ projectionFiber (gaussFamilyRelevantCut k (m-1)
        (originalGaussCutSkeleton C.domain) family) (Sum.elim p a) ↔
        originalGaussRelevantCutLift F (m-1) inner outer cuts r a w) →
      ∃ chart : Fin C.count ⊕ Fin J → OriginalGaussBufferedChart F (m-1) outer,
        (∀ j, (chart j).domain = projectionFiber (tag j).domain p ∧ (chart j).domain ⊆ planarCoordinateBox (T+r)) ∧
        ∀ a w, inner a w → a ∈ planarCoordinateBox T →
          let g := originalGaussLiftFrame (n := m-1) F a w
          let F' := originalUpperCoefficientPullback F g
          let x := Sum.elim p (Sum.elim (Sum.elim F' g) (Sum.elim a w))
          ∀ b, OriginalGaussRetainedBall F (m-1) outer a w R
            (fun z => originalGaussRootTransport g (z-a) (b (z-a))) → GaussLocalDisc F' (m-1) R ρ b →
          (∀ j, x ∈ (tag j).eligible → (chart j).Eligible a w (r/4)) ∧ ∃ j, x ∈ (tag j).eligible := by
  classical
  let cuts := originalGaussCutSkeleton C.domain
  have hCuts := originalGaussCutSkeleton_definable C.domain
    (fun i => hasPolynomialSignDescription_definable (C.domain_sign i))
  let TI (i : Fin C.count) : GaussJointBufferedTag k := {
    domain := gaussFamilyInteriorDomain family C i
    domain_def := gauss_familyInteriorDomain_definable family C i hModels
    eligible := {x | x ∘ gaussFamilyJoinInteriorIndex k ∈ gaussJointInteriorEligible C i (gaussCutSQ k 0) cuts}
    eligible_def := (gauss_jointInteriorEligible_definable C i (gaussCutSQ k 0) cuts hCuts).preimage_comp (gaussFamilyJoinInteriorIndex k) }
  let TC (i : Fin J) : GaussJointBufferedTag k := {
    domain := {x | x ∘ gaussFamilyJoinCutChartIndex k ∈ gaussMonotoneChartDomain (tags i)}
    domain_def := (gauss_monotoneChartDomain_definable (tags i)).preimage_comp (gaussFamilyJoinCutChartIndex k)
    eligible := originalGaussCutTagEligible (m-1) (gaussCutSQ k 0) (gaussCutSQ k 1) (gaussCutSQ k 2) (tags i).graph
    eligible_def := originalGaussCutTagEligible_definable _ _ _ _ (tags i).graph_def }
  let tag := Sum.elim TI TC
  refine ⟨tag,?_⟩
  intro F q B s d r R ρ T hd hr hR hρ p cut models inner outer hActual
  have hActual' (a w : OriginalGaussPlane) (hw : Sum.elim (Sum.elim p a) w ∈
      gaussFamilyRelevantCut k (m-1) cuts family) : originalGaussRelevantCutLift F (m-1) inner outer cut r a w :=
    (hActual a w).mp hw
  have hbox : cut ⊆ planarCoordinateBox T := gauss_cutSkeleton_stays_in_box C p
  have hI (i : Fin C.count) := gauss_openInterior_chart models C i F q B s d r R ρ T hd
  have hC (i : Fin J) := gauss_actual_tag_buffered_cut (tags i) p F (m-1) inner outer r T hr hbox hActual'
  dsimp only at hI
  choose I hID hIR hIB hIE using hI
  choose V hVD hVB hVE using hC
  let chart := Sum.elim I V
  refine ⟨chart,?_,?_⟩
  · rintro (i|i)
    · exact ⟨(hID i).trans (gauss_familyInteriorDomain_fiber family C i p).symm,(hIB i).trans (planarCoordinateBox_mono (by linarith only [hr]))⟩
    · refine ⟨(hVD i).trans ?_,hVB i⟩
      ext a
      change Sum.elim (Sum.elim p (fun _ : Unit => r)) a ∈ gaussMonotoneChartDomain (tags i) ↔
        Sum.elim p a ∘ gaussFamilyJoinCutChartIndex k ∈ gaussMonotoneChartDomain (tags i)
      rw [gauss_family_cutIndex_specialize]
      rfl
  intro a w hInner hBox g F' x b hb hU
  let b₀ := fun z => originalGaussRootTransport g (z-a) (b (z-a))
  have hb₀ : OriginalGaussRetainedBall F (m-1) outer a w (5*r) b₀ :=
    ⟨hb.1,hb.2.1.mono (ball_subset_ball hR),fun z hz => hb.2.2 z (ball_subset_ball hR hz)⟩
  have hInt (i : Fin C.count) : x ∈ (TI i).eligible ↔
      (Sum.elim p a ∈ C.domain i ∧ C.sectionMap i (Sum.elim p a) = w) ∧
        ¬∃ z ∈ cut, dist a z ≤ r/4 := by
    change x ∘ gaussFamilyJoinInteriorIndex k ∈ gaussJointInteriorEligible C i (gaussCutSQ k 0) cuts ↔ _
    rw [show x ∘ gaussFamilyJoinInteriorIndex k = Sum.elim (Sum.elim p a) w from gauss_family_interiorIndex_specialize p F' g a w]
    rfl
  have hCut (i : Fin J) : x ∈ (TC i).eligible ↔
      ∃ z, dist a z ≤ r/4 ∧ Sum.elim (Sum.elim p z) (b₀ z) ∈ (tags i).graph :=
    gauss_tag_eligible_exact F' p (gaussCutSQ k 0) (gaussCutSQ k 1) (gaussCutSQ k 2) a w g (tags i).graph hr hR hρ b hU
  constructor
  · rintro (i|i) h
    · obtain ⟨⟨ha,hw⟩,hFar⟩ := (hInt i).mp h
      exact hIE i a w ha hw hFar hr b₀ hb₀
    · obtain ⟨z,hz,hw⟩ := (hCut i).mp h
      exact hVE i a w z hz b₀ hb₀ hw
  · by_cases hNear : ∃ z ∈ cut, dist a z ≤ r/4
    · obtain ⟨z,hz,hD⟩ := hNear
      have hRel := originalGauss_inner_root_near_cut_retains_lift F (m-1) inner outer cut r
        a w z hInner hz hD b₀ hb₀
      obtain ⟨i,hi⟩ := hCov p z (b₀ z) ((hActual z (b₀ z)).mpr hRel)
      exact ⟨.inr i,(hCut i).mpr ⟨z,hD,hi⟩⟩
    · have ha : a ∈ ball a R := mem_ball_self (by linarith only [hr,hR])
      have hw : w ∈ originalGaussRegularRootSet F (m-1) (a 0) (a 1) := hb.1 ▸ (hb.2.2 a ha).1
      have hw' := (gauss_actual_target_regular_exact F q B s d r R ρ T a w).mpr hw
      obtain ⟨i,hi,he⟩ := (C.cover _ hBox w).mp hw'
      exact ⟨.inl i,(hInt i).mpr ⟨⟨hi,he.symm⟩,hNear⟩⟩

end PaperI
