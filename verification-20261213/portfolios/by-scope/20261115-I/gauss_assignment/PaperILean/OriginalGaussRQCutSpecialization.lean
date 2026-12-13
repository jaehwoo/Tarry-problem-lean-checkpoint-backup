import PaperILean.OriginalGaussRQOriginalBall
import PaperILean.OriginalGaussCutCatalogue

/-! I1319's witness relation specialized to the actual original RQ state,
with its full fixed-model windows and the normalized unique root disc. -/
noncomputable section
namespace PaperI
open Set Metric FirstOrder
open scoped Matrix
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

abbrev GaussCutPhaseParam (k : ℕ) :=
  (((MonomialIndex k ⊕ GaussPhysicalCoordinates) ⊕ GaussWindowSize) ⊕ GaussWindowSize) ⊕ Fin 4

def gaussCutPhaseParams {k : ℕ} (F : CoefficientSpace k) (q : PhysicalSpace)
    (B : PositiveFrame) (s : OriginalGaussWindowBounds) (d : Fin 3 → ℝ)
    (r R ρ T : ℝ) : GaussCutPhaseParam k → ℝ :=
  Sum.elim (Sum.elim (Sum.elim (Sum.elim F (Sum.elim q (fun ij => B.val ij.1 ij.2)))
    (gaussRQWindowCoordinates false s d B.val.det))
    (gaussRQWindowCoordinates true s d B.val.det)) ![r,R,ρ,T]

def gaussCutPhasePolynomial {k : ℕ} (p : GaussCutPhaseParam k → ℝ) : CoefficientSpace k :=
  p ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl

def gaussCutSQ (k : ℕ) (i : Fin 4) : GaussCutPhaseParam k := .inr i

abbrev GaussCutWitnessCoords (k : ℕ) := GaussCutPhaseParam k ⊕ OriginalGaussCutWitness k

private def gaussCutWitnessLift (k : ℕ) : OriginalGaussLiftCoordinates k → GaussCutWitnessCoords k :=
  Sum.elim (Sum.elim (.inl ∘ .inl ∘ .inl ∘ .inl ∘ .inl) (.inr ∘ .inr ∘ .inl)) (.inr ∘ .inr ∘ .inr)

private def gaussCutWitnessRQ (k : ℕ) : GaussRQLiftInput k → GaussCutWitnessCoords k :=
  Sum.elim (gaussCutWitnessLift k) (.inl ∘ .inl ∘ .inl ∘ .inl ∘ .inr)

private def gaussCutWitnessInnerWindows (k : ℕ) : GaussWindowSize → GaussCutWitnessCoords k :=
  .inl ∘ .inl ∘ .inl ∘ .inr

private def gaussCutWitnessFrame (k : ℕ) : (OriginalGaussLiftCoordinates k ⊕ Fin 6) →
    GaussCutWitnessCoords k :=
  Sum.elim (gaussCutWitnessLift k) (.inr ∘ .inl ∘ .inr)

private def gaussCutWitnessPhase (k : ℕ) : ((MonomialIndex k ⊕ Fin 6) ⊕ MonomialIndex k) →
    GaussCutWitnessCoords k :=
  Sum.elim (Sum.elim (.inl ∘ .inl ∘ .inl ∘ .inl ∘ .inl) (.inr ∘ .inl ∘ .inr))
    (.inr ∘ .inl ∘ .inl)

def gaussActualCutWitness (k n : ℕ) (models : Set (CoefficientSpace k)) :
    Set (GaussCutWitnessCoords k → ℝ) :=
  {x | x ∘ gaussCutWitnessFrame k ∈ selectedFunctionGraph univ
      (fun y : OriginalGaussLiftCoordinates k → ℝ => originalGaussLiftFrame (n := n)
        (y ∘ Sum.inl ∘ Sum.inl) (y ∘ Sum.inl ∘ Sum.inr) (y ∘ Sum.inr)) ∧
    x ∘ gaussCutWitnessPhase k ∈ selectedFunctionGraph univ
      (fun y : (MonomialIndex k ⊕ Fin 6) → ℝ => originalUpperCoefficientPullback (y ∘ Sum.inl) (y ∘ Sum.inr)) ∧
    ∃ M ∈ models, Sum.elim (x ∘ gaussCutWitnessRQ k)
      (Sum.elim M (x ∘ gaussCutWitnessInnerWindows k)) ∈ gaussRQAdmissibilityWithModel k n false}

theorem gauss_actualCutWitness_definable (k n : ℕ) (models : Set (CoefficientSpace k))
    (hM : (univ : Set ℝ).Definable Language.ring models) :
    (univ : Set ℝ).Definable Language.ring (gaussActualCutWitness k n models) := by
  have hModelFamily : (univ : Set ℝ).Definable Language.ring
      {x : (GaussCutWitnessCoords k ⊕ MonomialIndex k) → ℝ | x ∘ Sum.inr ∈ models} := hM.preimage_comp Sum.inr
  have hInner := gauss_joint_admissible_projection_definable (n := n) false
    (gaussCutWitnessInnerWindows k) (gaussCutWitnessRQ k) _ hModelFamily
  exact ((originalGauss_joint_lift_frame_definable k n).preimage_comp (gaussCutWitnessFrame k)).inter
    (((originalGauss_joint_coefficient_pullback_definable k).preimage_comp (gaussCutWitnessPhase k)).inter hInner)

theorem gauss_actual_cutWitness_exact {k n : ℕ} (F J : CoefficientSpace k)
    (q : PhysicalSpace) (B : PositiveFrame) (s : OriginalGaussWindowBounds) (d : Fin 3 → ℝ)
    (r R ρ T δ : ℝ) (models : Set (CoefficientSpace k)) (a w : OriginalGaussPlane) (g : Fin 6 → ℝ)
    (hd : ∀ i, 0 < d i) (hδ : 0 < δ) (hgaps : OriginalGaussWindowMargins s δ) :
    Sum.elim (gaussCutPhaseParams F q B s d r R ρ T) (Sum.elim (Sum.elim J g) (Sum.elim a w)) ∈
      gaussActualCutWitness k n models ↔
    g = originalGaussLiftFrame (n := n) F a w ∧ J = originalUpperCoefficientPullback F g ∧
      gaussOriginalInner F n q B d s models a w := by
  let g₀ := originalGaussLiftFrame (n := n) F a w
  let B' := gauss_rqPositiveFrame B g₀
  let S := originalGaussAugmentedPullback F q B.val g₀
  obtain ⟨he,h₀,h₁⟩ := gauss_rqSortedShape_spec B'
  have hB : B'.val = S.2.2 := rfl
  have hDet : S.2.2.det = B.val.det := gauss_rqPositiveFrame_det B g₀
  have ha : (![a 0,a 1] : OriginalGaussPlane) = a := by
    ext i
    fin_cases i <;> rfl
  have hr (M : CoefficientSpace k) :
      gauss_windowTests false (gaussWindowActualCoordinates S
        ![gaussRootNormalPivot F n a w,gaussRootFirstCurvature F n a w,gaussRootHessianDet F n a w] M
        (gaussRQWindowCoordinates false s d B.val.det)) ↔
      OriginalGaussInnerTests s S.1 M S.2.1 B' (gauss_rqSortedShape B') d
        (gaussRootNormalPivot F n a w) (gaussRootFirstCurvature F n a w) (gaussRootHessianDet F n a w) := by
    rw [gauss_rq_windowTests_inner_iff s S B' _ d M _ _ _ _ hB he h₀ h₁ hd,hDet,eq_self,and_true]
  let p := gaussCutPhaseParams F q B s d r R ρ T
  let x := Sum.elim p (Sum.elim (Sum.elim J g) (Sum.elim a w))
  let y := Sum.elim (Sum.elim F a) w
  let v : GaussPhysicalCoordinates → ℝ := Sum.elim q (fun ij => B.val ij.1 ij.2)
  let f := Sum.elim F g
  have hf : x ∘ gaussCutWitnessFrame k = Sum.elim y g := by
    ext i
    rcases i with ((i|i)|i)|i <;> rfl
  have hJ : x ∘ gaussCutWitnessPhase k = Sum.elim f J := by
    ext i
    rcases i with (i|i)|i <;> rfl
  have hQ : x ∘ gaussCutWitnessRQ k = Sum.elim y v := by
    ext i
    rcases i with ((i|i)|i)|(i|i) <;> rfl
  have hI : x ∘ gaussCutWitnessInnerWindows k = gaussRQWindowCoordinates false s d B.val.det := rfl
  have hv (M : CoefficientSpace k) :
      gaussWindowReadout n (Sum.elim (Sum.elim y v) (Sum.elim M (gaussRQWindowCoordinates false s d B.val.det))) =
      gaussWindowActualCoordinates S
        ![gaussRootNormalPivot F n a w,gaussRootFirstCurvature F n a w,gaussRootHessianDet F n a w]
        M (gaussRQWindowCoordinates false s d B.val.det) := by
    have hS : gaussRQStateAt n (Sum.elim y v) = S := rfl
    have hP : gaussRQPivotsAt n (Sum.elim y v) =
        ![gaussRootNormalPivot F n a w,gaussRootFirstCurvature F n a w,gaussRootHessianDet F n a w] := rfl
    change Sum.elim (Sum.elim (Sum.elim (augmentedStateCoordinates k (gaussRQStateAt n (Sum.elim y v)))
      (gaussRQPivotsAt n (Sum.elim y v))) M) (gaussRQWindowCoordinates false s d B.val.det) = _
    rw [hS,hP]
    rfl
  change x ∈ gaussActualCutWitness k n models ↔ _
  simp only [gaussActualCutWitness,mem_setOf_eq,hf,hJ,hQ,hI,selectedFunctionGraph,mem_univ,
    true_and,Sum.elim_inl,Sum.elim_inr,gaussRQAdmissibilityWithModel,hv]
  change ((g₀ = g) ∧ (originalUpperCoefficientPullback F g = J) ∧
    ∃ M ∈ models, y ∈ originalGaussJointRegularRelation k n ∧
      gauss_windowTests false (gaussWindowActualCoordinates S
        ![gaussRootNormalPivot F n a w,gaussRootFirstCurvature F n a w,gaussRootHessianDet F n a w] M
        (gaussRQWindowCoordinates false s d B.val.det))) ↔ _
  have hreg : (Sum.elim (Sum.elim F a) w ∈ originalGaussJointRegularRelation k n) ↔
      w ∈ originalGaussRegularRootSet F n (a 0) (a 1) := by
    have h := originalGaussJointRegularRelation_fiber F n (a 0) (a 1)
    rw [ha] at h
    exact Set.ext_iff.mp h w
  constructor
  · rintro ⟨hg,hJ,M,hM,hreg',hinner⟩
    have hW := (hreg.mp hreg')
    have hEq : originalGaussParameterEquations F n (a,w) = 0 := by
      rw [originalGaussParameterEquations_apply]
      ext i
      fin_cases i
      · exact hW.1
      · exact hW.2.1
    exact ⟨hg.symm,hJ.symm,hEq,M,hM,(hr M).mp hinner⟩
  · rintro ⟨hg,hJ,hEq,M,hM,hInner⟩
    change OriginalGaussInnerTests s S.1 M S.2.1 B' (gauss_rqSortedShape B') d
      (gaussRootNormalPivot F n a w) (gaussRootFirstCurvature F n a w) (gaussRootHessianDet F n a w) at hInner
    have hκ : gaussRootNormalPivot F n a w ≠ 0 :=
      abs_pos.mp ((hδ.trans_le ((le_add_of_nonneg_left hgaps.normalOut).trans hgaps.normal)).trans_le hInner.normal)
    have hR : gaussRootFirstCurvature F n a w ≠ 0 := abs_pos.mp
      ((hδ.trans_le ((le_add_of_nonneg_left hgaps.curvatureOut).trans hgaps.curvature)).trans_le hInner.curvature)
    have hW := (originalGauss_rational_actual_regular_root F a w hEq hκ hR).1
    exact ⟨hg.symm,hJ.symm,M,hM,hreg.mpr hW,(hr M).mpr hInner⟩

def gaussActualTargetRegular (k n : ℕ) : Set (OriginalGaussCutVariables (GaussCutPhaseParam k) → ℝ) :=
  {x | Sum.elim (Sum.elim (gaussCutPhasePolynomial (x ∘ Sum.inl ∘ Sum.inl))
    (x ∘ Sum.inl ∘ Sum.inr)) (x ∘ Sum.inr) ∈ originalGaussJointRegularRelation k n}

theorem gauss_actualTargetRegular_definable (k n : ℕ) :
    (univ : Set ℝ).Definable Language.ring (gaussActualTargetRegular k n) := by
  let j : OriginalGaussLiftCoordinates k → OriginalGaussCutVariables (GaussCutPhaseParam k) :=
    Sum.elim (Sum.elim (.inl ∘ .inl ∘ .inl ∘ .inl ∘ .inl ∘ .inl) (.inl ∘ .inr)) .inr
  have h := (originalGaussJointRegularRelation_definable k n).preimage_comp j
  have hJ (x : OriginalGaussCutVariables (GaussCutPhaseParam k) → ℝ) : x ∘ j =
      Sum.elim (Sum.elim (gaussCutPhasePolynomial (x ∘ Sum.inl ∘ Sum.inl))
        (x ∘ Sum.inl ∘ Sum.inr)) (x ∘ Sum.inr) := by
    ext i
    rcases i with (i|i)|i <;> rfl
  simpa only [gaussActualTargetRegular,hJ] using h

def gaussActualRelevantCut (k n : ℕ) (cut : Set ((GaussCutPhaseParam k ⊕ Fin 2) → ℝ))
    (models : Set (CoefficientSpace k)) : Set (OriginalGaussCutVariables (GaussCutPhaseParam k) → ℝ) :=
  originalGaussJointRelevantCutRelation (k := k) n (gaussCutSQ k 0) (gaussCutSQ k 1) (gaussCutSQ k 2)
    cut (gaussActualCutWitness k n models) ∩ gaussActualTargetRegular k n

theorem gauss_actualRelevantCut_definable (k n : ℕ)
    (cut : Set ((GaussCutPhaseParam k ⊕ Fin 2) → ℝ)) (models : Set (CoefficientSpace k))
    (hc : (univ : Set ℝ).Definable Language.ring cut)
    (hM : (univ : Set ℝ).Definable Language.ring models) :
    (univ : Set ℝ).Definable Language.ring (gaussActualRelevantCut k n cut models) :=
  (originalGaussJointRelevantCutRelation_definable _ _ _ _ _ hc (gauss_actualCutWitness_definable k n models hM)).inter
    (gauss_actualTargetRegular_definable k n)

theorem gauss_actualRelevantCut_finite {k m : ℕ}
    (hBez : PublishedBivariateNonsingularBezout) (hm : 2 ≤ m) (hmk : m ≤ k/2)
    (cut : Set ((GaussCutPhaseParam k ⊕ Fin 2) → ℝ)) (models : Set (CoefficientSpace k))
    (p : (GaussCutPhaseParam k ⊕ Fin 2) → ℝ) :
    (projectionFiber (gaussActualRelevantCut k (m-1) cut models) p).Finite := by
  apply (published_originalGauss_joint_fibers_finite hBez k m hm hmk
    (Sum.elim (gaussCutPhasePolynomial (p ∘ Sum.inl)) (p ∘ Sum.inr))).subset
  intro w hw
  exact hw.2

/-- All eligible cut points, in both Hessian signs, belong to the catalogue
for the same original lift. The regular-target intersection only controls
irrelevant malformed parameter fibers and preserves all actual fibers. -/
theorem gauss_actualRelevantCut_exact (k : ℕ)
    (hBez : PublishedBivariateNonsingularBezout) (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hQE : PublishedRealSemialgebraicity)
    (m : ℕ) (hm : 2 ≤ m) (hmk : m ≤ k/2)
    (cut : Set ((GaussCutPhaseParam k ⊕ Fin 2) → ℝ)) (models : Set (CoefficientSpace k))
    (hCut : (univ : Set ℝ).Definable Language.ring cut)
    (hModel : (univ : Set ℝ).Definable Language.ring models) :
    ∃ C₀ L A : ℝ, 1 ≤ C₀ ∧ 1 ≤ L ∧ 1 ≤ A ∧
    let R := gaussRQRadius C₀ L A
    let ρ := gaussRQDisc C₀
    ∃ C : CylindricalFiniteGraphCover 2 cut (gaussActualRelevantCut k (m-1) cut models),
      Nonempty (PlanarGraphRefinement C) ∧
      (∀ s K δ, 1 ≤ s.launchNorm → 1 ≤ K → 0 < δ → 0 < R s K δ ∧ 0 < ρ s K δ) ∧
      ∀ (F : CoefficientSpace k) (q : PhysicalSpace) (B : PositiveFrame) (d : Fin 3 → ℝ)
        (s : OriginalGaussWindowBounds) (K δ r T : ℝ),
        (∀ i, 0 < d i) → 1 ≤ K → 0 < δ → K⁻¹ ≤ δ → OriginalGaussWindowMargins s δ →
        0 < r → 5*r ≤ R s K δ →
        let p := gaussCutPhaseParams F q B s d r (R s K δ) (ρ s K δ) T
        ∀ a w, w ∈ projectionFiber (gaussActualRelevantCut k (m-1) cut models) (Sum.elim p a) ↔
          originalGaussRelevantCutLift F (m-1) (gaussOriginalInner F (m-1) q B d s models)
            (gaussOriginalOuter F (m-1) q B d s models) (projectionFiber cut p) r a w := by
  obtain ⟨C₀,L,A,hC₀,hL,hA,hPos,hBall⟩ := gauss_actual_inner_original_ball k
  let R := gaussRQRadius C₀ L A
  let ρ := gaussRQDisc C₀
  obtain ⟨C⟩ := published_cylindrical_finite_graph_cover hCAD hQE 2 cut
    (gaussActualRelevantCut k (m-1) cut models) (hQE.finite_sign_description _ hCut)
    (hQE.finite_sign_description _ (gauss_actualRelevantCut_definable k (m-1) cut models hCut hModel))
    (fun p _ => gauss_actualRelevantCut_finite hBez hm hmk cut models p)
  refine ⟨C₀,L,A,hC₀,hL,hA,C,published_planar_graph_refinement hCAD hQE C,hPos,?_⟩
  intro F q B d s K δ r T hd hK hδ hKδ hg hr hrR p
  have hR := hPos s K δ hg.launchNorm hK hδ
  have hWitness : ∀ a w, gaussOriginalInner F (m-1) q B d s models a w ↔ ∃ J g,
      Sum.elim p (Sum.elim (Sum.elim J g) (Sum.elim a w)) ∈ gaussActualCutWitness k (m-1) models := by
    intro a w
    constructor
    · intro h
      let g := originalGaussLiftFrame (n := m-1) F a w
      exact ⟨originalUpperCoefficientPullback F g,g,
        (gauss_actual_cutWitness_exact F _ q B s d r _ _ T δ models a w g hd hδ hg).mpr ⟨rfl,rfl,h⟩⟩
    · rintro ⟨J,g,h⟩
      exact ((gauss_actual_cutWitness_exact F J q B s d r _ _ T δ models a w g hd hδ hg).mp h).2.2
  have hLocal (J : CoefficientSpace k) (g : Fin 6 → ℝ) (a w : OriginalGaussPlane)
      (hW : Sum.elim p (Sum.elim (Sum.elim J g) (Sum.elim a w)) ∈ gaussActualCutWitness k (m-1) models) :
      ∃ b : OriginalGaussPlane → OriginalGaussPlane,
        OriginalGaussRetainedBall F (m-1) (gaussOriginalOuter F (m-1) q B d s models) a w (R s K δ)
          (fun z => originalGaussRootTransport g (z-a) (b (z-a))) ∧
        ∀ t ∈ ball (0 : OriginalGaussPlane) (R s K δ),
          b t ∈ closedBall 0 (ρ s K δ) ∧ originalGaussParameterEquations J (m-1) (t,b t) = 0 ∧
          ∀ v ∈ closedBall (0 : OriginalGaussPlane) (ρ s K δ),
            originalGaussParameterEquations J (m-1) (t,v) = 0 → v = b t := by
    obtain ⟨hg',hJ,hInner⟩ := (gauss_actual_cutWitness_exact F J q B s d r _ _ T δ models a w g hd hδ hg).mp hW
    subst J
    subst g
    obtain ⟨b,hb,hU,_⟩ := hBall m hm hmk F q B d s K δ models a w hd hK hδ hKδ hg hInner
    exact ⟨b,hb,hU⟩
  have hExact := originalGaussJointRelevantCutRelation_exact (m := m)
    (gaussCutSQ k 0) (gaussCutSQ k 1) (gaussCutSQ k 2) cut (gaussActualCutWitness k (m-1) models) p F
    (gaussOriginalInner F (m-1) q B d s models) (gaussOriginalOuter F (m-1) q B d s models)
    hR.1 hR.2.le hr hrR hWitness hLocal
  intro a w
  change ((w ∈ projectionFiber (originalGaussJointRelevantCutRelation (k := k) (m-1)
      (gaussCutSQ k 0) (gaussCutSQ k 1) (gaussCutSQ k 2) cut (gaussActualCutWitness k (m-1) models))
      (Sum.elim p a)) ∧ Sum.elim (Sum.elim F a) w ∈ originalGaussJointRegularRelation k (m-1)) ↔ _
  have ha : (![a 0,a 1] : OriginalGaussPlane) = a := by
    ext i
    fin_cases i <;> rfl
  have hreg := originalGaussJointRegularRelation_fiber F (m-1) (a 0) (a 1)
  rw [ha] at hreg
  rw [hExact a w]
  constructor
  · exact And.left
  · intro h
    obtain ⟨b,hb⟩ := originalGauss_relevant_cut_has_retained_ball F (m-1) _ _ _ r hr a w h
    have hw := (hb.2.2 a (mem_ball_self (by positivity : 0 < 4*r))).1
    rw [hb.1] at hw
    exact ⟨h,(Set.ext_iff.mp hreg w).mpr hw⟩

end PaperI
