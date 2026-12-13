import PaperILean.Nov17GaussActualAmplitudes
import PaperILean.OriginalGaussRQOriginalBall

/-! Retaining inverse bounds at the same actual lifted point. The explicit
positive cutoffs may either already be in the input windows or be enforced
when constructing an assignment with the same inner tests and model set. -/

noncomputable section
namespace PaperI.GaussWidths
open Set MeasureTheory

def gaussTightOuterPivots (s : OriginalGaussWindowBounds) (δ : ℝ) : OriginalGaussWindowBounds :=
  {s with normalOut := max s.normalOut (δ/2)
          curvatureOut := max s.curvatureOut (δ/2)
          detOut := max s.detOut (δ/2)}

theorem gaussTightOuterPivots_margins
    (s : OriginalGaussWindowBounds) (δ : ℝ) (hδ : 0<δ)
    (h : OriginalGaussWindowMargins s δ) :
    OriginalGaussWindowMargins (gaussTightOuterPivots s δ) (δ/2) := by
  refine {
    launchNorm := h.launchNorm
    augmented := by dsimp [gaussTightOuterPivots]; linarith only [hδ,h.augmented]
    defect := by dsimp [gaussTightOuterPivots]; linarith only [hδ,h.defect]
    position := by dsimp [gaussTightOuterPivots]; linarith only [hδ,h.position]
    matrix := by dsimp [gaussTightOuterPivots]; linarith only [hδ,h.matrix]
    shapeOut := h.shapeOut
    shapeMin := by dsimp [gaussTightOuterPivots]; linarith only [hδ,h.shapeMin]
    shapeMax := by dsimp [gaussTightOuterPivots]; linarith only [hδ,h.shapeMax]
    shapeSize := h.shapeSize
    stopOut := h.stopOut
    stop := by dsimp [gaussTightOuterPivots]; linarith only [hδ,h.stop]
    stopSize := h.stopSize
    normalOut := h.normalOut.trans (le_max_left _ _)
    normal := ?_
    normalMax := by dsimp [gaussTightOuterPivots]; linarith only [hδ,h.normalMax]
    curvatureOut := h.curvatureOut.trans (le_max_left _ _)
    curvature := ?_
    curvatureMax := by dsimp [gaussTightOuterPivots]; linarith only [hδ,h.curvatureMax]
    detOut := h.detOut.trans (le_max_left _ _)
    det := ?_
    detMax := by dsimp [gaussTightOuterPivots]; linarith only [hδ,h.detMax]
  }
  · dsimp [gaussTightOuterPivots]
    rw [← max_add_add_right]
    exact max_le_iff.mpr ⟨by linarith only [hδ,h.normal],by linarith only [h.normalOut,h.normal]⟩
  · dsimp [gaussTightOuterPivots]
    rw [← max_add_add_right]
    exact max_le_iff.mpr ⟨by linarith only [hδ,h.curvature],by linarith only [h.curvatureOut,h.curvature]⟩
  · dsimp [gaussTightOuterPivots]
    rw [← max_add_add_right]
    exact max_le_iff.mpr ⟨by linarith only [hδ,h.det],by linarith only [h.detOut,h.det]⟩

theorem gaussTightOuterPivots_inner_iff {k n : ℕ} (F : CoefficientSpace k)
    (q : PhysicalSpace) (B : PositiveFrame) (d : Fin 3→ℝ) (s : OriginalGaussWindowBounds)
    (δ : ℝ) (models : Set (CoefficientSpace k)) (a w : OriginalGaussPlane) :
    gaussOriginalInner F n q B d (gaussTightOuterPivots s δ) models a w ↔
      gaussOriginalInner F n q B d s models a w := by
  constructor <;> rintro ⟨hroot,M,hM,h⟩ <;> refine ⟨hroot,M,hM,?_⟩ <;>
    exact ⟨h.state,h.defect,h.position,h.matrix,h.shape,h.stop,h.normal,h.normalMax,
      h.curvature,h.curvatureMax,h.determinant,h.determinantMax⟩

theorem gaussTightOuterPivots_outer {k n : ℕ} (F : CoefficientSpace k)
    (q : PhysicalSpace) (B : PositiveFrame) (d : Fin 3→ℝ) (s : OriginalGaussWindowBounds)
    (δ : ℝ) (models : Set (CoefficientSpace k)) (a w : OriginalGaussPlane)
    (h : gaussOriginalOuter F n q B d (gaussTightOuterPivots s δ) models a w) :
    gaussOriginalOuter F n q B d s models a w := by
  obtain ⟨M,hM,h⟩ := h
  exact ⟨M,hM, h.augmented,h.defect,h.position,h.matrix,h.determinantPhysical,h.shape,h.stop,
    ⟨(le_max_left _ _).trans_lt h.normal.1,h.normal.2⟩,
    ⟨(le_max_left _ _).trans_lt h.curvature.1,h.curvature.2⟩,
    ⟨(le_max_left _ _).trans_lt h.determinant.1,h.determinant.2⟩⟩

theorem gauss_outer_amplitude_readout {k n : ℕ} (F : CoefficientSpace k)
    (q : PhysicalSpace) (B : PositiveFrame) (d : Fin 3→ℝ) (s : OriginalGaussWindowBounds)
    (models : Set (CoefficientSpace k)) (a w : OriginalGaussPlane)
    (h : gaussOriginalOuter F n q B d s models a w)
    {ε B₀ : ℝ} (hε : 0<ε) (hBudget : s.outerNorm≤B₀)
    (hnormal : ε≤s.normalOut) (hcurv : ε≤s.curvatureOut) (hdet : ε≤s.detOut) :
    coefficientEuclideanNorm (originalUpperCoefficientPullback F
      (originalGaussLiftFrame (n:=n) F a w))≤B₀ ∧
    gaussRootNormalPivot F n a w≠0 ∧
    gaussRootFirstCurvature F n a w≠0 ∧
    |(gaussRootNormalPivot F n a w)⁻¹|≤ε⁻¹ ∧
    |(gaussRootFirstCurvature F n a w)⁻¹|≤ε⁻¹ ∧
    |(gaussRootHessianDet F n a w)⁻¹|≤ε⁻¹ := by
  obtain ⟨M,_,hW⟩ := h
  let S := originalGaussAugmentedPullback F q B.val (originalGaussLiftFrame (n:=n) F a w)
  have hNorm : coefficientEuclideanNorm S.1 ≤ augmentedStateNorm S := by
    apply (sq_le_sq₀ (coordinateL2Norm_nonneg _) (augmentedStateNorm_nonneg S)).1
    rw [augmentedStateNorm_sq_eq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have ha : coefficientEuclideanNorm S.1≤B₀ := hNorm.trans (hW.augmented.le.trans hBudget)
  have hN := hnormal.trans_lt hW.normal.1
  have hR := hcurv.trans_lt hW.curvature.1
  have hD := hdet.trans_lt hW.determinant.1
  have hi (x : ℝ) (hx : ε≤|x|) : |x⁻¹|≤ε⁻¹ := by
    rw [abs_inv]
    exact inv_anti₀ hε hx
  exact ⟨ha,abs_pos.mp (hε.trans hN),abs_pos.mp (hε.trans hR),hi _ hN.le,hi _ hR.le,hi _ hD.le⟩

theorem gauss_tight_outer_amplitude_readout {k n : ℕ} (F : CoefficientSpace k)
    (q : PhysicalSpace) (B : PositiveFrame) (d : Fin 3→ℝ) (s : OriginalGaussWindowBounds)
    (models : Set (CoefficientSpace k)) (a w : OriginalGaussPlane) {δ B₀ : ℝ} (hδ : 0<δ)
    (hBudget : s.outerNorm≤B₀)
    (h : gaussOriginalOuter F n q B d (gaussTightOuterPivots s δ) models a w) :
    coefficientEuclideanNorm (originalUpperCoefficientPullback F
      (originalGaussLiftFrame (n:=n) F a w))≤B₀ ∧
    gaussRootNormalPivot F n a w≠0 ∧
    gaussRootFirstCurvature F n a w≠0 ∧
    |(gaussRootNormalPivot F n a w)⁻¹|≤(δ/2)⁻¹ ∧
    |(gaussRootFirstCurvature F n a w)⁻¹|≤(δ/2)⁻¹ ∧
    |(gaussRootHessianDet F n a w)⁻¹|≤(δ/2)⁻¹ :=
  gauss_outer_amplitude_readout F q B d (gaussTightOuterPivots s δ) models a w h
    (by positivity) hBudget (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)

end PaperI.GaussWidths
