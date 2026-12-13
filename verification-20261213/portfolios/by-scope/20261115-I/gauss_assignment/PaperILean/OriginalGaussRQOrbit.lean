import PaperILean.OriginalGaussRQAdmissibility
import PaperILean.OriginalGaussRootBallPredicate

/-! Same-orbit transport for the complete physical Gauss windows. -/

noncomputable section
namespace PaperI
open Set Filter Metric
open scoped Matrix Topology
open FirstOrder
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

def gaussRootPhysicalPoint (a w : OriginalGaussPlane) : PhysicalSpace := ![w 0,w 1,a 1]

def gaussRootNormalPivot {k : ℕ} (F : CoefficientSpace k) (n : ℕ)
    (a w : OriginalGaussPlane) : ℝ :=
  originalNormalPhase F (n+1) (gaussRootPhysicalPoint a w)

def gaussRootFirstCurvature {k : ℕ} (F : CoefficientSpace k) (n : ℕ)
    (a w : OriginalGaussPlane) : ℝ :=
  originalGaussNormalHessian (originalNormalPhase F n) (gaussRootPhysicalPoint a w) ![1,0] ![1,0]

def gaussRootHessianDet {k : ℕ} (F : CoefficientSpace k) (n : ℕ)
    (a w : OriginalGaussPlane) : ℝ :=
  originalGaussReadoutHessianDet (originalNormalPhase F n) (gaussRootPhysicalPoint a w)

theorem gaussRootHessianDet_eq {k n : ℕ} (F : CoefficientSpace k)
    (a w : OriginalGaussPlane) (c : OriginalGaussPlane → ℝ)
    (hc₀ : c ![w 1,a 1] = w 0)
    (hc : ContDiffAt ℝ 2 c ![w 1,a 1])
    (hroot : ∀ᶠ v in 𝓝 (![w 1,a 1] : OriginalGaussPlane),
      originalNormalPhase F n (originalNormalLift c v) = 0)
    (hκ : gaussRootNormalPivot F n a w ≠ 0) :
    gaussRootHessianDet F n a w = (originalGaussGraphHessian c ![w 1,a 1]).det := by
  let v : OriginalGaussPlane := ![w 1,a 1]
  let X := gaussRootPhysicalPoint a w
  let G := originalNormalPhase F n
  have hX : originalNormalLift c v = X := by
    simp only [originalNormalLift, v, hc₀, X, gaussRootPhysicalPoint]
    rfl
  have hK : fderiv ℝ G (originalNormalLift c v) ![1,0,0] ≠ 0 := by
    change fderiv ℝ (originalNormalPhase F n) (originalNormalLift c v) ![1,0,0] ≠ 0
    rw [hX,originalNormalPhase_dx]
    exact hκ
  have hG : ContDiffAt ℝ 2 G (originalNormalLift c v) :=
    (originalNormalPhase_contDiff F n 2).contDiffAt
  have d (u t : OriginalGaussPlane) :
      fderiv ℝ (fun x => fderiv ℝ c x u) v t = fderiv ℝ (fderiv ℝ c) v t u := by
    have h := ((hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    rw [(h.clm_apply (hasFDerivAt_const u v)).fderiv]
    simp [v]
  have H (u t : OriginalGaussPlane) :
      originalGaussNormalHessian G X u t = fderiv ℝ (fun x => fderiv ℝ c x u) v t := by
    rw [d]
    simpa only [hX] using originalGaussNormalHessian_eq G c v u t hG hc hroot hK
  change originalGaussReadoutHessianDet G X = _
  rw [originalGaussGraphHessian_det c v hc]
  unfold originalGaussReadoutHessianDet
  rw [H,H,H,H]
  change originalGaussR c v * originalGaussT c v -
    originalGaussS c v * fderiv ℝ (originalGaussCz c) v ![1,0] =
    originalGaussR c v * originalGaussT c v - originalGaussS c v^2
  rw [originalGauss_mixed_partials c v hc]
  ring

theorem gaussRootFirstCurvature_eq {k n : ℕ} (F : CoefficientSpace k)
    (a w : OriginalGaussPlane) (c : OriginalGaussPlane → ℝ)
    (hc₀ : c ![w 1,a 1] = w 0)
    (hc : ContDiffAt ℝ 2 c ![w 1,a 1])
    (hroot : ∀ᶠ v in 𝓝 (![w 1,a 1] : OriginalGaussPlane),
      originalNormalPhase F n (originalNormalLift c v) = 0)
    (hκ : gaussRootNormalPivot F n a w ≠ 0) :
    gaussRootFirstCurvature F n a w = originalGaussR c ![w 1,a 1] := by
  let v : OriginalGaussPlane := ![w 1,a 1]
  let X := gaussRootPhysicalPoint a w
  let G := originalNormalPhase F n
  have hX : originalNormalLift c v = X := by
    simp only [originalNormalLift,v,hc₀,X,gaussRootPhysicalPoint]
    rfl
  have hK : fderiv ℝ G (originalNormalLift c v) ![1,0,0] ≠ 0 := by
    change fderiv ℝ (originalNormalPhase F n) (originalNormalLift c v) ![1,0,0] ≠ 0
    rw [hX,originalNormalPhase_dx]
    exact hκ
  have hG : ContDiffAt ℝ 2 G (originalNormalLift c v) :=
    (originalNormalPhase_contDiff F n 2).contDiffAt
  have H := originalGaussNormalHessian_eq G c v ![1,0] ![1,0] hG hc hroot hK
  rw [hX] at H
  change originalGaussNormalHessian G X ![1,0] ![1,0] =
    fderiv ℝ (fun x => fderiv ℝ c x ![1,0]) v ![1,0]
  rw [H]
  have h := ((hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  rw [(h.clm_apply (hasFDerivAt_const (![1,0] : OriginalGaussPlane) v)).fderiv]
  simp [v]

theorem gauss_graphPullback_hessian_det (c : OriginalGaussPlane → ℝ)
    (g : Fin 6 → ℝ) (v : OriginalGaussPlane)
    (hc : ContDiffAt ℝ 2 c (originalGaussGraphBaseChange g v)) :
    (originalGaussGraphHessian (originalGaussGraphPullback g c) v).det =
      (originalGaussGraphHessian c (originalGaussGraphBaseChange g v)).det := by
  rw [originalGaussGraphHessian_det _ _ (originalGaussGraphPullback_contDiffAt g c v 2 hc),
    originalGaussGraphHessian_det _ _ hc, originalGaussGraphPullback_R c g v hc,
    originalGaussGraphPullback_S c g v hc, originalGaussGraphPullback_T c g v hc]
  ring

theorem gauss_augmented_pullback_comp {k : ℕ} (F : CoefficientSpace k)
    (q : PhysicalSpace) (B : Matrix (Fin 3) (Fin 3) ℝ) (g h : Fin 6 → ℝ) :
    originalGaussAugmentedPullback F q B (originalUpperAffineComp g h) =
      originalGaussAugmentedPullback (originalUpperCoefficientPullback F g)
        (q + B *ᵥ ![g 2,g 4,g 5]) (B * originalUpperLinearMatrix g) h := by
  refine Prod.ext (originalUpperCoefficientPullback_comp _ _ _).symm (Prod.ext ?_ ?_)
  · let c (u : Fin 6 → ℝ) : PhysicalSpace := ![u 2,u 4,u 5]
    have he : c (originalUpperAffineComp g h) = originalUpperAffineEval g (c h) := by
      ext i
      fin_cases i <;> simp [c,originalUpperAffineComp,originalUpperAffineEval] <;> ring
    change q + B *ᵥ c (originalUpperAffineComp g h) = q + B *ᵥ c g +
      (B*originalUpperLinearMatrix g) *ᵥ c h
    rw [he,originalUpperAffineEval_eq_affinePoint,affinePoint_eq_frame,
      frameLinearMap_apply,Matrix.mulVec_add,Matrix.mulVec_mulVec,add_assoc]
  · change B * originalUpperLinearMatrix (originalUpperAffineComp g h) =
      (B * originalUpperLinearMatrix g) * originalUpperLinearMatrix h
    rw [Matrix.mul_assoc]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [originalUpperAffineComp,originalUpperLinearMatrix,
      Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

def gauss_rqPositiveFrame (B : PositiveFrame) (g : Fin 6 → ℝ) : PositiveFrame :=
  ⟨B.val * originalUpperLinearMatrix g,by
    simpa [Matrix.det_mul,originalUpperLinearMatrix,Matrix.det_fin_three] using B.property⟩

theorem gauss_rqPositiveFrame_det (B : PositiveFrame) (g : Fin 6 → ℝ) :
    (gauss_rqPositiveFrame B g).val.det = B.val.det := by
  simp [gauss_rqPositiveFrame, Matrix.det_mul, originalUpperLinearMatrix, Matrix.det_fin_three]

def gauss_rqSortedShape (B : PositiveFrame) : Fin 3 → ℝ :=
  fun i => descendingSingularValues B.val (Fin.rev i)

theorem gauss_rqSortedShape_spec (B : PositiveFrame) :
    HasFrameSingularValues B (gauss_rqSortedShape B) ∧
      gauss_rqSortedShape B 0 ≤ gauss_rqSortedShape B 1 ∧
      gauss_rqSortedShape B 1 ≤ gauss_rqSortedShape B 2 := by
  refine ⟨⟨Fin.revPerm.trans (singularValueOrder B.val),fun i => rfl⟩, ?_, ?_⟩
  · apply descendingSingularValues_antitone
    decide
  · apply descendingSingularValues_antitone
    decide

end PaperI
