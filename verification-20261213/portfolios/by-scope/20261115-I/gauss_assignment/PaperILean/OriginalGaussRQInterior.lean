import PaperILean.OriginalGaussRQCutSpecialization
import PaperILean.OriginalGaussCutCells
import PaperILean.PlanarBoundedSearch

/-! The bounded original root charts and their off-cut buffered interiors. -/
noncomputable section
namespace PaperI
open Set Metric FirstOrder Filter
open scoped Topology Matrix
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

private def gaussOuterLiftCoords (k : ℕ) : GaussRQLiftInput k → OriginalGaussCutVariables (GaussCutPhaseParam k) :=
  Sum.elim
    (Sum.elim (Sum.elim (.inl ∘ .inl ∘ .inl ∘ .inl ∘ .inl ∘ .inl) (.inl ∘ .inr)) .inr)
    (.inl ∘ .inl ∘ .inl ∘ .inl ∘ .inl ∘ .inr)

private def gaussOuterWindowCoords (k : ℕ) : GaussWindowSize → OriginalGaussCutVariables (GaussCutPhaseParam k) :=
  .inl ∘ .inl ∘ .inl ∘ .inr

def gaussJointOriginalOuter (k n : ℕ) (models : Set (CoefficientSpace k)) :
    Set (OriginalGaussCutVariables (GaussCutPhaseParam k) → ℝ) :=
  {x | ∃ M ∈ models, Sum.elim (x ∘ gaussOuterLiftCoords k) (Sum.elim M (x ∘ gaussOuterWindowCoords k)) ∈
    gaussRQAdmissibilityWithModel k n true}

theorem gauss_joint_originalOuter_definable {k n : ℕ} (models : Set (CoefficientSpace k))
    (hM : (univ : Set ℝ).Definable Language.ring models) :
    (univ : Set ℝ).Definable Language.ring (gaussJointOriginalOuter k n models) :=
  gauss_joint_admissible_projection_definable true (gaussOuterWindowCoords k) (gaussOuterLiftCoords k) _
    (hM.preimage_comp Sum.inr)

theorem gauss_joint_originalOuter_exact {k n : ℕ} (F : CoefficientSpace k)
    (q : PhysicalSpace) (B : PositiveFrame) (s : OriginalGaussWindowBounds) (d : Fin 3 → ℝ)
    (r R ρ T : ℝ) (models : Set (CoefficientSpace k)) (a w : OriginalGaussPlane) (hd : ∀ i, 0 < d i) :
    Sum.elim (Sum.elim (gaussCutPhaseParams F q B s d r R ρ T) a) w ∈ gaussJointOriginalOuter k n models ↔
      w ∈ originalGaussRegularRootSet F n (a 0) (a 1) ∧ gaussOriginalOuter F n q B d s models a w := by
  let p := gaussCutPhaseParams F q B s d r R ρ T
  let x := Sum.elim (Sum.elim p a) w
  let y := Sum.elim (Sum.elim F a) w
  let v : GaussPhysicalCoordinates → ℝ := Sum.elim q (fun ij => B.val ij.1 ij.2)
  let S := originalGaussAugmentedPullback F q B.val (originalGaussLiftFrame (n := n) F a w)
  let B' := gauss_rqPositiveFrame B (originalGaussLiftFrame (n := n) F a w)
  obtain ⟨he,h₀,h₁⟩ := gauss_rqSortedShape_spec B'
  have hY : x ∘ gaussOuterLiftCoords k = Sum.elim y v := by
    ext i
    rcases i with ((i|i)|i)|(i|i) <;> rfl
  have hO : x ∘ gaussOuterWindowCoords k = gaussRQWindowCoordinates true s d B.val.det := rfl
  have ha : (![a 0,a 1] : OriginalGaussPlane) = a := by
    ext i
    fin_cases i <;> rfl
  have hreg : y ∈ originalGaussJointRegularRelation k n ↔ w ∈ originalGaussRegularRootSet F n (a 0) (a 1) := by
    have h := originalGaussJointRegularRelation_fiber F n (a 0) (a 1)
    rw [ha] at h
    exact Set.ext_iff.mp h w
  have hw (M : CoefficientSpace k) :
      gaussWindowReadout n (Sum.elim (Sum.elim y v) (Sum.elim M (gaussRQWindowCoordinates true s d B.val.det))) =
      gaussWindowActualCoordinates S
        ![gaussRootNormalPivot F n a w,gaussRootFirstCurvature F n a w,gaussRootHessianDet F n a w]
        M (gaussRQWindowCoordinates true s d B.val.det) := by
    have hS : gaussRQStateAt n (Sum.elim y v) = S := rfl
    have hP : gaussRQPivotsAt n (Sum.elim y v) =
        ![gaussRootNormalPivot F n a w,gaussRootFirstCurvature F n a w,gaussRootHessianDet F n a w] := rfl
    change Sum.elim (Sum.elim (Sum.elim (augmentedStateCoordinates k (gaussRQStateAt n (Sum.elim y v)))
      (gaussRQPivotsAt n (Sum.elim y v))) M) (gaussRQWindowCoordinates true s d B.val.det) = _
    rw [hS,hP]
    rfl
  change x ∈ gaussJointOriginalOuter k n models ↔ _
  simp only [gaussJointOriginalOuter,mem_setOf_eq,hY,hO,gaussRQAdmissibilityWithModel,Sum.elim_inl,hw]
  have hEq (M : CoefficientSpace k) := gauss_rq_windowTests_outer_iff s S B' (gauss_rqSortedShape B') d M
    (gaussRootNormalPivot F n a w) (gaussRootFirstCurvature F n a w) (gaussRootHessianDet F n a w)
    B.val.det (show B'.val = S.2.2 from rfl) he h₀ h₁ hd
  change (∃ M ∈ models, y ∈ originalGaussJointRegularRelation k n ∧
    gauss_windowTests true (gaussWindowActualCoordinates S
      ![gaussRootNormalPivot F n a w,gaussRootFirstCurvature F n a w,gaussRootHessianDet F n a w]
      M (gaussRQWindowCoordinates true s d B.val.det))) ↔ _
  simp only [hreg,hEq]
  constructor
  · rintro ⟨M,hM,hR,h⟩
    exact ⟨hR,M,hM,h⟩
  · rintro ⟨hR,M,hM,h⟩
    exact ⟨M,hM,hR,h⟩

def gaussBoundedCarrier (k : ℕ) : Set ((GaussCutPhaseParam k ⊕ Fin 2) → ℝ) :=
  {q | q ∘ Sum.inr ∈ planarCoordinateBox (q (.inl (gaussCutSQ k 3)))}

theorem gauss_boundedCarrier_definable (k : ℕ) :
    (univ : Set ℝ).Definable Language.ring (gaussBoundedCarrier k) := by
  let T := GaussCutPhaseParam k ⊕ Fin 2
  let r : MvPolynomial T ℝ := MvPolynomial.X (.inl (gaussCutSQ k 3))
  let p (i : Fin 2) : MvPolynomial T ℝ := MvPolynomial.X (.inr i)
  have h := realDefinable_finite_all (fun i =>
    (realPolynomial_le_definable (p i) r).inter (realPolynomial_le_definable (-p i) r))
  convert h using 1
  ext x
  simp only [gaussBoundedCarrier,mem_setOf_eq,planarCoordinateBox,
    mem_inter_iff,p,r,MvPolynomial.eval_X,map_neg,Function.comp_apply,abs_le]
  constructor
  · intro h i
    exact ⟨(h i).2,by linarith only [(h i).1]⟩
  · intro h i
    exact ⟨by linarith only [(h i).2],(h i).1⟩

theorem published_gauss_bounded_carrier_cover {k m : ℕ}
    (hBez : PublishedBivariateNonsingularBezout) (hm : 2 ≤ m) (hmk : m ≤ k/2)
    (hCAD : PublishedCylindricalInitialBandDecomposition) (hQE : PublishedRealSemialgebraicity) :
    Nonempty (CylindricalFiniteGraphCover 2 (gaussBoundedCarrier k) (gaussActualTargetRegular k (m-1))) := by
  apply published_cylindrical_finite_graph_cover hCAD hQE 2
  · exact hQE.finite_sign_description _ (gauss_boundedCarrier_definable k)
  · exact hQE.finite_sign_description _ (gauss_actualTargetRegular_definable k (m-1))
  · intro p hp
    apply (published_originalGauss_joint_fibers_finite hBez k m hm hmk
      (Sum.elim (gaussCutPhasePolynomial (p ∘ Sum.inl)) (p ∘ Sum.inr))).subset
    intro w hw
    exact hw

def gaussJointInteriorDomain {k n : ℕ} (models : Set (CoefficientSpace k))
    (C : CylindricalFiniteGraphCover 2 (gaussBoundedCarrier k) (gaussActualTargetRegular k n))
    (i : Fin C.count) : Set ((GaussCutPhaseParam k ⊕ Fin 2) → ℝ) :=
  {x | x ∘ Sum.inr ∈ interior (projectionFiber
    (projectionDomain (selectedFunctionGraph (C.domain i) (C.sectionMap i) ∩ gaussJointOriginalOuter k n models))
    (x ∘ Sum.inl))}

theorem gauss_jointInteriorDomain_definable {k n : ℕ} (models : Set (CoefficientSpace k))
    (C : CylindricalFiniteGraphCover 2 (gaussBoundedCarrier k) (gaussActualTargetRegular k n))
    (i : Fin C.count) (hM : (univ : Set ℝ).Definable Language.ring models) :
    (univ : Set ℝ).Definable Language.ring (gaussJointInteriorDomain models C i) :=
  originalGauss_interior_fiber_definable _ (realDefinable_exists
    ((hasPolynomialSignDescription_definable (C.graph_sign i)).inter (gauss_joint_originalOuter_definable models hM)))

end PaperI
