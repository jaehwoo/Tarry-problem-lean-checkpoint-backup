import PaperILean.OriginalGaussRQEligibility
import PaperILean.OriginalGaussRQPlanarFormat

/-! Assemble the cut charts and off-cut charts from the same original lift.
All chart domains and label-eligibility formulas precede the phase. -/
noncomputable section
namespace PaperI
open Set FirstOrder Metric
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

structure GaussJointBufferedTag (k : ℕ) where
  domain : Set ((GaussCutPhaseParam k ⊕ Fin 2) → ℝ)
  eligible : Set (GaussCutWitnessCoords k → ℝ)
  domain_def : (univ : Set ℝ).Definable Language.ring domain
  eligible_def : (univ : Set ℝ).Definable Language.ring eligible

private def gaussJoinCutChartIndex (k : ℕ) : OriginalGaussCutParameters (GaussCutPhaseParam k) ⊕ Fin 2 →
    GaussCutPhaseParam k ⊕ Fin 2 :=
  Sum.elim (Sum.elim Sum.inl (fun _ => .inl (gaussCutSQ k 0))) Sum.inr

private def gaussJoinInteriorIndex (k : ℕ) : OriginalGaussCutVariables (GaussCutPhaseParam k) → GaussCutWitnessCoords k :=
  Sum.elim (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr ∘ Sum.inl)) (Sum.inr ∘ Sum.inr ∘ Sum.inr)

private theorem gauss_interiorIndex_specialize {k : ℕ} (p : GaussCutPhaseParam k → ℝ)
    (J : CoefficientSpace k) (g : Fin 6 → ℝ) (a w : OriginalGaussPlane) :
    Sum.elim p (Sum.elim (Sum.elim J g) (Sum.elim a w)) ∘ gaussJoinInteriorIndex k =
      Sum.elim (Sum.elim p a) w := by
  ext i
  rcases i with (i|i)|i <;> rfl

private theorem gauss_cutIndex_specialize {k : ℕ} (p : GaussCutPhaseParam k → ℝ)
    (a : OriginalGaussPlane) :
    Sum.elim p a ∘ gaussJoinCutChartIndex k = Sum.elim (Sum.elim p (fun _ => p (gaussCutSQ k 0))) a := by
  ext i
  rcases i with (i|i)|i <;> rfl

abbrev GaussLocalDisc {k : ℕ} (J : CoefficientSpace k) (n : ℕ) (R ρ : ℝ)
    (b : OriginalGaussPlane → OriginalGaussPlane) : Prop :=
  ∀ t ∈ ball (0 : OriginalGaussPlane) R,
    b t ∈ closedBall 0 ρ ∧ originalGaussParameterEquations J n (t,b t) = 0 ∧
      ∀ v ∈ closedBall (0 : OriginalGaussPlane) ρ,
        originalGaussParameterEquations J n (t,v) = 0 → v = b t

theorem gauss_joint_buffered_atlas_of_exact_cut_catalogue {k m J : ℕ}
    (models : Set (CoefficientSpace k)) (hModels : (univ : Set ℝ).Definable Language.ring models)
    (C : CylindricalFiniteGraphCover 2 (gaussBoundedCarrier k) (gaussActualTargetRegular k (m-1)))
    (D : CylindricalFiniteGraphCover 2 (originalGaussCutSkeleton C.domain)
      (gaussActualRelevantCut k (m-1) (originalGaussCutSkeleton C.domain) models))
    (tags : Fin J → GaussMonotoneLiftTag D)
    (hCov : ∀ p a w, w ∈ projectionFiber (gaussActualRelevantCut k (m-1)
      (originalGaussCutSkeleton C.domain) models) (Sum.elim p a) →
      ∃ i, Sum.elim (Sum.elim p a) w ∈ (tags i).graph) :
    ∃ tag : Fin C.count ⊕ Fin J → GaussJointBufferedTag k,
      ∀ (F : CoefficientSpace k) (q : PhysicalSpace) (B : PositiveFrame) (s : OriginalGaussWindowBounds)
        (d : Fin 3 → ℝ) (r R ρ T : ℝ), (∀ i, 0 < d i) → 0 < r → 5*r ≤ R → 0 ≤ ρ →
      let p := gaussCutPhaseParams F q B s d r R ρ T
      let cuts := projectionFiber (originalGaussCutSkeleton C.domain) p
      let inner := gaussOriginalInner F (m-1) q B d s models
      let outer := gaussOriginalOuter F (m-1) q B d s models
      (∀ a w, w ∈ projectionFiber (gaussActualRelevantCut k (m-1)
        (originalGaussCutSkeleton C.domain) models) (Sum.elim p a) ↔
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
    domain := gaussJointInteriorDomain models C i
    domain_def := gauss_jointInteriorDomain_definable models C i hModels
    eligible := {x | x ∘ gaussJoinInteriorIndex k ∈ gaussJointInteriorEligible C i (gaussCutSQ k 0) cuts}
    eligible_def := (gauss_jointInteriorEligible_definable C i (gaussCutSQ k 0) cuts hCuts).preimage_comp (gaussJoinInteriorIndex k) }
  let TC (i : Fin J) : GaussJointBufferedTag k := {
    domain := {x | x ∘ gaussJoinCutChartIndex k ∈ gaussMonotoneChartDomain (tags i)}
    domain_def := (gauss_monotoneChartDomain_definable (tags i)).preimage_comp (gaussJoinCutChartIndex k)
    eligible := originalGaussCutTagEligible (m-1) (gaussCutSQ k 0) (gaussCutSQ k 1) (gaussCutSQ k 2) (tags i).graph
    eligible_def := originalGaussCutTagEligible_definable _ _ _ _ (tags i).graph_def }
  let tag := Sum.elim TI TC
  refine ⟨tag,?_⟩
  intro F q B s d r R ρ T hd hr hR hρ p cut inner outer hActual
  have hActual' (a w : OriginalGaussPlane) (hw : Sum.elim (Sum.elim p a) w ∈
      gaussActualRelevantCut k (m-1) cuts models) : originalGaussRelevantCutLift F (m-1) inner outer cut r a w :=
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
    · exact ⟨hID i,(hIB i).trans (planarCoordinateBox_mono (by linarith only [hr]))⟩
    · refine ⟨(hVD i).trans ?_,hVB i⟩
      ext a
      change Sum.elim (Sum.elim p (fun _ : Unit => r)) a ∈ gaussMonotoneChartDomain (tags i) ↔
        Sum.elim p a ∘ gaussJoinCutChartIndex k ∈ gaussMonotoneChartDomain (tags i)
      rw [gauss_cutIndex_specialize]
      rfl
  intro a w hInner hBox g F' x b hb hU
  let b₀ := fun z => originalGaussRootTransport g (z-a) (b (z-a))
  have hb₀ : OriginalGaussRetainedBall F (m-1) outer a w (5*r) b₀ :=
    ⟨hb.1,hb.2.1.mono (ball_subset_ball hR),fun z hz => hb.2.2 z (ball_subset_ball hR hz)⟩
  have hInt (i : Fin C.count) : x ∈ (TI i).eligible ↔
      (Sum.elim p a ∈ C.domain i ∧ C.sectionMap i (Sum.elim p a) = w) ∧
        ¬∃ z ∈ cut, dist a z ≤ r/4 := by
    change x ∘ gaussJoinInteriorIndex k ∈ gaussJointInteriorEligible C i (gaussCutSQ k 0) cuts ↔ _
    rw [show x ∘ gaussJoinInteriorIndex k = Sum.elim (Sum.elim p a) w from gauss_interiorIndex_specialize p F' g a w]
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
