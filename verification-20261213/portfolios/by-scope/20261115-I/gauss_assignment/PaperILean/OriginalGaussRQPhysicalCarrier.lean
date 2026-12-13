import PaperILean.OriginalGaussRQAssignmentWindow
import PaperILean.CommonNullRQWindow
import PaperILean.SampleMinorVolume

/-! The original diagonal RQ map bounds the absolute Gauss coordinates while
both chart and packing radii remain independent of the smallest singular value. -/
noncomputable section
namespace PaperI
open Set Matrix

private theorem gauss_carrier_matrix_entry {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |M i j| ≤ matrixFullHSNorm M := by
  apply (sq_le_sq₀ (abs_nonneg _) (matrixFullHSNorm_nonneg _)).mp
  rw [sq_abs,matrixFullHSNorm_sq]
  have h : (M i j)^2 ≤ ∑ j', (M i j')^2 :=
    Finset.single_le_sum (fun j' _ => sq_nonneg (M i j')) (Finset.mem_univ j)
  exact h.trans (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg (fun j' _ => sq_nonneg (M i' j')))
    (Finset.mem_univ i))

theorem gauss_RQ_carrier_at_inner_lift {k n : ℕ} (F : CoefficientSpace k)
    (B : PositiveFrame) (D d : Fin 3 → ℝ) (s : OriginalGaussWindowBounds) (models : Set (CoefficientSpace k))
    (a w : OriginalGaussPlane) (P d₁ : ℝ) (b : ℕ)
    (hP : 2 ≤ P) (hd₁ : 0 < d₁) (hOne : d₁ ≤ 1)
    (hD : ∀ i, 0 < D i) (hInv : ∀ i, (D i)⁻¹ ≤ 2*d₁⁻¹) (hB : B.val = Matrix.diagonal D)
    (hNorm : s.launchNorm ≤ P^b) (hI : gaussOriginalInner F n 0 B d s models a w) :
    let g := originalGaussLiftFrame (n := n) F a w
    let T := P^(b+5)*d₁⁻¹
    2 ≤ T ∧ (∀ i, |g i| ≤ T) ∧ a ∈ planarCoordinateBox T ∧
      Real.log T ≤ (b+5+1 : ℕ)*(1+Real.log P+Real.log d₁⁻¹) := by
  intro g T
  obtain ⟨_,M,_,h⟩ := hI
  let X := gaussFramePhysicalCenter 0 B g
  let A := gauss_rqPositiveFrame B g
  let J := originalUpperCoefficientPullback F g
  have hs : augmentedStateNorm (J,(X,A.val)) ≤ P^b := h.state.trans hNorm
  have hAff : physicalAffineNorm (X,A.val)^2 = physicalEuclideanNorm X^2 + matrixFullHSNorm A.val^2 := by
    rw [physicalAffineNorm_sq,physicalEuclideanNorm,coordinateL2Norm_sq,matrixFullHSNorm_sq]
  have hp : physicalEuclideanNorm X ≤ augmentedStateNorm (J,(X,A.val)) := by
    apply (sq_le_sq₀ (physicalEuclideanNorm_nonneg _) (augmentedStateNorm_nonneg _)).mp
    rw [augmentedStateNorm_sq_eq]
    change _ ≤ coefficientEuclideanNorm J^2 + physicalAffineNorm (X,A.val)^2
    rw [hAff]
    nlinarith only [sq_nonneg (coefficientEuclideanNorm J),sq_nonneg (matrixFullHSNorm A.val)]
  have hm : matrixFullHSNorm A.val ≤ augmentedStateNorm (J,(X,A.val)) := by
    apply (sq_le_sq₀ (matrixFullHSNorm_nonneg _) (augmentedStateNorm_nonneg _)).mp
    rw [augmentedStateNorm_sq_eq]
    change _ ≤ coefficientEuclideanNorm J^2 + physicalAffineNorm (X,A.val)^2
    rw [hAff]
    nlinarith only [sq_nonneg (coefficientEuclideanNorm J),sq_nonneg (physicalEuclideanNorm X)]
  have hM (i j) : |(diagonal D * originalUpperLinearMatrix g) i j| ≤ P^b := by
    have he : A.val = diagonal D * originalUpperLinearMatrix g := by
      change B.val * originalUpperLinearMatrix g = _
      rw [hB]
    rw [← he]
    exact (gauss_carrier_matrix_entry A.val i j).trans (hm.trans hs)
  have hX (i) : |(diagonal D *ᵥ (![g 2,g 4,g 5] : PhysicalSpace)) i| ≤ P^b := by
    have he : X = diagonal D *ᵥ (![g 2,g 4,g 5] : PhysicalSpace) := by
      simp [X,gaussFramePhysicalCenter,hB]
    rw [← he]
    exact (SampleMinorVolume.abs_le_coordinateL2Norm X i).trans (hp.trans hs)
  obtain ⟨hT,hg,_,hLog⟩ := CommonNullAssignment.actual_rq_physical_coordinate_window
    (r := (0 : Fin 6 → ℝ)) (physPow := b) (qPow := 0) hP hd₁ hOne hD hInv hM hX (by simp)
  refine ⟨hT,fun i => (hg i).1,?_,?_⟩
  · intro i
    fin_cases i
    · exact (hg 0).1
    · exact (hg 5).1
  · simpa only [Nat.add_zero,Nat.cast_add,Nat.cast_one] using hLog

end PaperI
