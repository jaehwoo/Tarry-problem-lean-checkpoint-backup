import PaperILean.OriginalGaussRQCutSkeleton
import PaperILean.OriginalJointComponentScales

/-! Retain every off-cut inner label in its original lifted CAD chart. -/
noncomputable section
namespace PaperI
open Set Filter Metric FirstOrder
open scoped Topology
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

private theorem continuous_gaussPackedPlane {α : Type*} [Finite α] (p : α → ℝ) :
    Continuous (fun a : OriginalGaussPlane => Sum.elim p a) := by
  apply continuous_pi
  intro j
  cases j
  · exact continuous_const
  · exact continuous_apply _

theorem gauss_actual_target_regular_exact {k n : ℕ} (F : CoefficientSpace k)
    (q : PhysicalSpace) (B : PositiveFrame) (s : OriginalGaussWindowBounds) (d : Fin 3 → ℝ)
    (r R ρ T : ℝ) (a w : OriginalGaussPlane) :
    w ∈ projectionFiber (gaussActualTargetRegular k n) (Sum.elim (gaussCutPhaseParams F q B s d r R ρ T) a) ↔
      w ∈ originalGaussRegularRootSet F n (a 0) (a 1) := by
  have ha : (![a 0,a 1] : OriginalGaussPlane) = a := by
    ext i
    fin_cases i <;> rfl
  have h := originalGaussJointRegularRelation_fiber F n (a 0) (a 1)
  rw [ha] at h
  exact Set.ext_iff.mp h w

theorem gauss_openInterior_chart {k n : ℕ} (models : Set (CoefficientSpace k))
    (C : CylindricalFiniteGraphCover 2 (gaussBoundedCarrier k) (gaussActualTargetRegular k n))
    (i : Fin C.count) (F : CoefficientSpace k) (q : PhysicalSpace) (B : PositiveFrame)
    (s : OriginalGaussWindowBounds) (d : Fin 3 → ℝ) (r R ρ T : ℝ) (hd : ∀ j, 0 < d j) :
    let p := gaussCutPhaseParams F q B s d r R ρ T
    let outer := gaussOriginalOuter F n q B d s models
    ∃ D : OriginalGaussBufferedChart F n outer,
      D.domain = projectionFiber (gaussJointInteriorDomain models C i) p ∧
      D.root = (fun a => C.sectionMap i (Sum.elim p a)) ∧ D.domain ⊆ planarCoordinateBox T ∧
      ∀ a w, Sum.elim p a ∈ C.domain i → C.sectionMap i (Sum.elim p a) = w →
        (¬∃ c ∈ projectionFiber (originalGaussCutSkeleton C.domain) p, dist a c ≤ r/4) → 0 < r →
        ∀ b, OriginalGaussRetainedBall F n outer a w (5*r) b → D.Eligible a w (r/4) := by
  intro p outer
  let Y := projectionFiber (C.domain i) p
  let branch (a : OriginalGaussPlane) := C.sectionMap i (Sum.elim p a)
  let W := {a | a ∈ Y ∧ outer a (branch a)}
  let E := interior W
  have hW (a : OriginalGaussPlane) : a ∈ W ↔
      a ∈ projectionFiber (projectionDomain
        (selectedFunctionGraph (C.domain i) (C.sectionMap i) ∩ gaussJointOriginalOuter k n models)) p := by
    change (Sum.elim p a ∈ C.domain i ∧ outer a (branch a)) ↔ ∃ w : OriginalGaussPlane, _
    constructor
    · rintro ⟨ha,ho⟩
      have hr : branch a ∈ projectionFiber (gaussActualTargetRegular k n) (Sum.elim p a) :=
        (C.cover _ (C.domain_subset i ha) _).mpr ⟨i,ha,rfl⟩
      have hreg := (gauss_actual_target_regular_exact F q B s d r R ρ T a (branch a)).mp hr
      refine ⟨branch a,⟨ha,rfl⟩,?_⟩
      exact (gauss_joint_originalOuter_exact F q B s d r R ρ T models a _ hd).mpr ⟨hreg,ho⟩
    · rintro ⟨w,⟨ha,heq⟩,hW⟩
      have hg := (gauss_joint_originalOuter_exact F q B s d r R ρ T models a w hd).mp hW
      exact ⟨ha,show outer a (branch a) from (show branch a=w from heq).symm ▸ hg.2⟩
  have hE : E = projectionFiber (gaussJointInteriorDomain models C i) p := by
    ext a
    have H := Set.ext hW
    change a ∈ interior W ↔ a ∈ interior (projectionFiber (projectionDomain
      (selectedFunctionGraph (C.domain i) (C.sectionMap i) ∩ gaussJointOriginalOuter k n models)) p)
    rw [H]
  have hB (a : OriginalGaussPlane) (ha : a ∈ Y) : a ∈ planarCoordinateBox T := C.domain_subset i ha
  have hC : ContinuousOn branch Y := (C.continuousOn i).comp (continuous_gaussPackedPlane p).continuousOn
    (fun _ ha => ha)
  have hreg (a : OriginalGaussPlane) (ha : a ∈ Y) : branch a ∈ originalGaussRegularRootSet F n (a 0) (a 1) :=
    (gauss_actual_target_regular_exact F q B s d r R ρ T a (branch a)).mp
      ((C.cover _ (C.domain_subset i ha) _).mpr ⟨i,ha,rfl⟩)
  have hsub : E ⊆ Y := fun a ha => (interior_subset ha).1
  have hbound := (planarCoordinateBox_euclidean_isBounded T).subset (image_mono hB)
  let D : OriginalGaussBufferedChart F n outer :=
    ⟨E,branch,isOpen_interior,hC.mono hsub,fun a ha => ⟨hreg a (hsub ha),(interior_subset ha).2⟩,
      hbound.subset (image_mono hsub)⟩
  refine ⟨D,hE,rfl,hsub.trans hB,?_⟩
  intro a w ha hw hfar hr b hb
  obtain ⟨D',hD',hRoot,hElig⟩ := originalGauss_interior_outer_section_buffer F n C.domain p i a w outer
    branch hC hreg hbound r hr ha hw hfar b hb
  exact ⟨(show D.domain = D'.domain from hD'.symm) ▸ hElig.1,(show D.root = D'.root from hRoot.symm) ▸ hElig.2⟩

theorem gauss_cutSkeleton_stays_in_box {k n : ℕ}
    (C : CylindricalFiniteGraphCover 2 (gaussBoundedCarrier k) (gaussActualTargetRegular k n))
    (p : GaussCutPhaseParam k → ℝ) :
    projectionFiber (originalGaussCutSkeleton C.domain) p ⊆ planarCoordinateBox (p (gaussCutSQ k 3)) := by
  have hclosed : IsClosed (planarCoordinateBox (p (gaussCutSQ k 3))) := by
    let A := fun j : Fin 2 => {x : OriginalGaussPlane | |x j| ≤ p (gaussCutSQ k 3)}
    have hA : ∀ j, IsClosed (A j) := fun j => isClosed_le (continuous_apply j).abs continuous_const
    have he : planarCoordinateBox (p (gaussCutSQ k 3)) = ⋂ j, A j := by ext a; simp [A,planarCoordinateBox]
    rw [he]
    exact isClosed_iInter hA
  rw [originalGaussCutSkeleton_fiber]
  apply iUnion_subset
  intro i
  exact frontier_subset_closure.trans (hclosed.closure_subset_iff.mpr (fun a ha => C.domain_subset i ha))

end PaperI
