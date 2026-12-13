import PaperILean.RegularSectionDifferential
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! The selected correction equation in I1420–1422 uses this derivative in
literal upper-affine slice coordinates and keeps every physical coefficient. -/

noncomputable section
namespace PaperI.RegularCorrectionDerivative

open Matrix
open RegularSectionDifferential

local instance : NormedAddCommGroup (Matrix (Fin 3) (Fin 3) ℝ) :=
  Matrix.normedAddCommGroup
local instance : NormedSpace ℝ (Matrix (Fin 3) (Fin 3) ℝ) := Matrix.normedSpace

private theorem upperLinearMatrix_zero :
    originalUpperLinearMatrix (0 : Fin 6 → ℝ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [originalUpperLinearMatrix, Matrix.one_apply]

private theorem upperTranslation_zero :
    (![0, 0, 0] : PhysicalSpace) = 0 := by
  ext i
  fin_cases i <;> rfl

@[simp] theorem augmentedPullback_zero {k : ℕ} (S : AugmentedState k) :
    augmentedPullback S 0 = S := by
  apply Prod.ext
  · simpa [augmentedPullback, originalUpperCoefficientPullback, upperLinearMatrix_zero,
      upperTranslation_zero] using affineCoefficientMap_identity k S.1
  · simp [augmentedPullback, physicalPullback, upperLinearMatrix_zero, upperTranslation_zero]

@[simp] theorem bodyCoordinates_zero (v : Fin 6 → ℝ) :
    originalAffineBodyCoordinates 0 v = v := by
  ext i
  fin_cases i <;> simp [originalAffineBodyCoordinates]

private theorem contDiff_original_physicalPullback (ell : PhysicalAffineData) :
    ContDiff ℝ ⊤ (physicalPullback ell) := by
  have ht : ContDiff ℝ ⊤ (fun g : Fin 6 → ℝ => ell.1 + ell.2 *ᵥ ![g 2, g 4, g 5]) := by
    rw [contDiff_pi]
    intro i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    fun_prop
  have hB : ContDiff ℝ ⊤ (fun g : Fin 6 → ℝ => ell.2 * originalUpperLinearMatrix g) := by
    -- Use the continuous equivalence between a finite matrix and its coordinate rows.
    change ContDiff ℝ ⊤ (fun g : Fin 6 → ℝ =>
      (ell.2 * originalUpperLinearMatrix g : Fin 3 → Fin 3 → ℝ))
    rw [contDiff_pi]
    intro i
    rw [contDiff_pi]
    intro j
    fin_cases j <;> simp [Matrix.mul_apply, originalUpperLinearMatrix,
      Fin.sum_univ_three] <;> fun_prop
  exact ht.prodMk hB

/-- Smoothness of the actual augmented action in the six group coordinates. -/
theorem contDiff_augmentedPullback {k : ℕ} (S : AugmentedState k) :
    ContDiff ℝ ⊤ (augmentedPullback S) :=
  (OriginalHaarOrbitBody.contDiff_orbit S.1).prodMk (contDiff_original_physicalPullback S.2)

private def augmentedCoordinatesCLM (k : ℕ) :
    AugmentedState k →L[ℝ] (AugmentedCoordinateIndex k → ℝ) :=
  (augmentedStateCoordinates k).toLinearMap.toContinuousLinearMap

private def coordinateProjection {k s : ℕ} (rows : Fin s → AugmentedCoordinateIndex k) :
    (AugmentedCoordinateIndex k → ℝ) →L[ℝ] (Fin s → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (rows i)

/-- The identity-based coordinate slice inserts the chosen generator coordinates. -/
def sliceInclusion {s : ℕ} (columns : Fin s → Fin 6) :
    (Fin s → ℝ) →L[ℝ] (Fin 6 → ℝ) :=
  (Matrix.toLin' (fun j i => if j = columns i then 1 else 0)).toContinuousLinearMap

/-- The manuscript's selected augmented output on its local coordinate slice. -/
def outputMap {k s : ℕ} (S : AugmentedState k)
    (rows : Fin s → AugmentedCoordinateIndex k) (columns : Fin s → Fin 6)
    (u : Fin s → ℝ) : Fin s → ℝ :=
  coordinateProjection rows (augmentedCoordinatesCLM k (augmentedPullback S (sliceInclusion columns u)))

theorem contDiff_outputMap {k s : ℕ} (S : AugmentedState k)
    (rows : Fin s → AugmentedCoordinateIndex k) (columns : Fin s → Fin 6) :
    ContDiff ℝ ⊤ (outputMap S rows columns) :=
  (coordinateProjection rows).contDiff.comp ((augmentedCoordinatesCLM k).contDiff.comp
    ((contDiff_augmentedPullback S).comp (sliceInclusion columns).contDiff))

private theorem mulVec_sliceInclusion {m s : ℕ} {ι : Type*} (R : Matrix ι (Fin m) ℝ)
    (columns : Fin s → Fin m) (v : Fin s → ℝ) :
    R *ᵥ ((Matrix.toLin' (fun j i => if j = columns i then 1 else 0)) v) =
      R.submatrix id columns *ᵥ v := by
  classical
  let Q : Matrix (Fin m) (Fin s) ℝ := fun j i => if j = columns i then 1 else 0
  change R *ᵥ (Matrix.toLin' Q v) = _
  have hmat : (R * Q : Matrix ι (Fin s) ℝ) = R.submatrix id columns := by
    apply Matrix.ext
    intro i j
    simp [Q, Matrix.mul_apply, Matrix.submatrix_apply, mul_ite]
  rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hmat]

/-- At the identity, the derivative is exactly the chosen square submatrix of
`R` in the source's fixed generator and augmented output coordinates. -/
theorem outputMap_hasFDerivAt_zero {k s : ℕ} (S : AugmentedState k)
    (rows : Fin s → AugmentedCoordinateIndex k) (columns : Fin s → Fin 6) :
    HasFDerivAt (outputMap S rows columns)
      (Matrix.toLin' ((augmentedOrbitMatrix k S).submatrix rows columns)).toContinuousLinearMap
      0 := by
  let D := fderiv ℝ (outputMap S rows columns) (0 : Fin s → ℝ)
  have hd : HasFDerivAt (outputMap S rows columns) D 0 :=
    ((contDiff_outputMap S rows columns).differentiable (by simp) 0).hasFDerivAt
  have hEq : D =
      (Matrix.toLin' ((augmentedOrbitMatrix k S).submatrix rows columns)).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    let path : ℝ → Fin s → ℝ := fun t => t • v
    have hp : HasDerivAt path v 0 := by
      simpa only [one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
    have hd0 : HasFDerivAt (outputMap S rows columns) D (path 0) := by simpa [path] using hd
    have hc := hd0.comp_hasDerivAt (0 : ℝ) hp
    have hs : HasDerivAt (fun t => sliceInclusion columns (path t))
        (sliceInclusion columns v) 0 :=
      (sliceInclusion columns).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hp
    have ho := coordinates_hasDerivAt_body S (fun t => sliceInclusion columns (path t))
      (sliceInclusion columns v) 0 hs
    have hr := (coordinateProjection rows).hasFDerivAt.comp_hasDerivAt (0 : ℝ) ho
    have h0 : sliceInclusion columns (path 0) = 0 := by simp [path]
    simp only [h0, augmentedPullback_zero, bodyCoordinates_zero] at hr
    change HasDerivAt (fun t => outputMap S rows columns (path t)) _ 0 at hr
    rw [hc.unique hr]
    change coordinateProjection rows (augmentedOrbitMatrix k S *ᵥ sliceInclusion columns v) =
      (Matrix.toLin' ((augmentedOrbitMatrix k S).submatrix rows columns)) v
    change coordinateProjection rows (augmentedOrbitMatrix k S *ᵥ
      Matrix.toLin' (fun j i => if j = columns i then 1 else 0) v) = _
    rw [mulVec_sliceInclusion, Matrix.toLin'_apply]
    rfl
  rwa [← hEq]

/-- The actual selected square pivot, viewed as a continuous linear equivalence. -/
def selectedPivot {k s : ℕ} (S : AugmentedState k)
    (rows : Fin s → AugmentedCoordinateIndex k) (columns : Fin s → Fin 6)
    (hdet : ((augmentedOrbitMatrix k S).submatrix rows columns).det ≠ 0) :
    (Fin s → ℝ) ≃L[ℝ] (Fin s → ℝ) :=
  let R := (augmentedOrbitMatrix k S).submatrix rows columns
  (R.toLinearEquiv' (R.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hdet))).toContinuousLinearEquiv

theorem outputMap_hasFDerivAt_selectedPivot {k s : ℕ} (S : AugmentedState k)
    (rows : Fin s → AugmentedCoordinateIndex k) (columns : Fin s → Fin 6)
    (hdet : ((augmentedOrbitMatrix k S).submatrix rows columns).det ≠ 0) :
    HasFDerivAt (outputMap S rows columns)
      (selectedPivot S rows columns hdet : (Fin s → ℝ) →L[ℝ] (Fin s → ℝ)) 0 :=
  outputMap_hasFDerivAt_zero S rows columns

/-- For a fixed base state and row selection this is the output map on the
whole six-dimensional upper-affine orbit. -/
def orbitOutputMap {k s : ℕ} (S : AugmentedState k)
    (rows : Fin s → AugmentedCoordinateIndex k) (g : Fin 6 → ℝ) : Fin s → ℝ :=
  coordinateProjection rows (augmentedCoordinatesCLM k (augmentedPullback S g))

theorem contDiff_orbitOutputMap {k s : ℕ} (S : AugmentedState k)
    (rows : Fin s → AugmentedCoordinateIndex k) :
    ContDiff ℝ ⊤ (orbitOutputMap S rows) :=
  (coordinateProjection rows).contDiff.comp ((augmentedCoordinatesCLM k).contDiff.comp
    (contDiff_augmentedPullback S))

/-- At a corrected group point, the derivative on the right-translated
selected columns is the selected minor evaluated at the corrected state. -/
theorem orbitOutputMap_fderiv_bodyMinor {k s : ℕ} (S : AugmentedState k)
    (rows : Fin s → AugmentedCoordinateIndex k) (columns : Fin s → Fin 6)
    (g : Fin 6 → ℝ) (v : Fin s → ℝ) :
    fderiv ℝ (orbitOutputMap S rows) g (originalUpperBodyVelocity g (sliceInclusion columns v)) =
      ((augmentedOrbitMatrix k (augmentedPullback S g)).submatrix rows columns) *ᵥ v := by
  let b := originalUpperBodyVelocity g (sliceInclusion columns v)
  let path : ℝ → Fin 6 → ℝ := fun t => g + t • b
  have hp : HasDerivAt path b 0 := by
    simpa only [zero_add, one_smul] using
      (hasDerivAt_const (0 : ℝ) g).add ((hasDerivAt_id (0 : ℝ)).smul_const b)
  have h0 : path 0 = g := by simp [path]
  have hd : HasFDerivAt (orbitOutputMap S rows) (fderiv ℝ (orbitOutputMap S rows) g) (path 0) := by
    rw [h0]
    exact ((contDiff_orbitOutputMap S rows).differentiable (by simp) g).hasFDerivAt
  have hc := hd.comp_hasDerivAt (0 : ℝ) hp
  have ho := coordinates_hasDerivAt_body S path b 0 hp
  rw [h0] at ho
  simp only [b, originalUpperBodyCoordinates_velocity] at ho
  have hr := (coordinateProjection rows).hasFDerivAt.comp_hasDerivAt (0 : ℝ) ho
  change HasDerivAt (orbitOutputMap S rows ∘ path) _ 0 at hr
  rw [hc.unique hr]
  change coordinateProjection rows (augmentedOrbitMatrix k (augmentedPullback S g) *ᵥ
    Matrix.toLin' (fun i j => if i = columns j then 1 else 0) v) = _
  rw [mulVec_sliceInclusion]
  rfl

/-- Every point in the open nonvanishing-pivot locus has surjective output
Jacobian. This is the regular-value input for both fiber dimensions. -/
theorem orbitOutputMap_fderiv_surjective {k s : ℕ} (S : AugmentedState k)
    (rows : Fin s → AugmentedCoordinateIndex k) (columns : Fin s → Fin 6)
    (g : Fin 6 → ℝ)
    (hdet : ((augmentedOrbitMatrix k (augmentedPullback S g)).submatrix rows columns).det ≠ 0) :
    Function.Surjective (fderiv ℝ (orbitOutputMap S rows) g) := by
  intro q
  let A := selectedPivot (augmentedPullback S g) rows columns hdet
  refine ⟨originalUpperBodyVelocity g (sliceInclusion columns (A.symm q)), ?_⟩
  rw [orbitOutputMap_fderiv_bodyMinor]
  exact A.apply_symm_apply q

/-- Exact translation covariance for the correction, including a nonzero
translation of the center and the full coefficient class modulo constants. -/
theorem directionalCoefficient_affine_covariance {k : ℕ} (F : CoefficientSpace k)
    (c : PhysicalSpace) (A : Matrix (Fin 3) (Fin 3) ℝ) (u : PhysicalSpace) :
    directionalCoefficientMap k u (affineCoefficientMap k c A F) =
      affineCoefficientMap k c A (directionalCoefficientMap k (A *ᵥ u) F) := by
  apply coefficient_ext
  intro x
  rw [phase_directionalCoefficientMap, phase_affineCoefficientMap,
    phase_directionalCoefficientMap, phase_directionalCoefficientMap,
    (hasFDerivAt_phase_affine k c A F x).fderiv,
    (hasFDerivAt_phase_affine k c A F 0).fderiv]
  simp only [ContinuousLinearMap.comp_apply, frameLinearMap_apply, affinePoint_eq_frame,
    Matrix.mulVec_zero, add_zero]
  rw [(hasFDerivAt_phase F (c + A *ᵥ x)).fderiv, (hasFDerivAt_phase F c).fderiv]
  ring

/-- The phase and physical translation components of the corrected orbit
have the asserted lower bound whenever the coordinate pullback and its
linear part have the displayed lower bounds. The physical affine matrix
of the original state is never inverted. -/
theorem translationStop_after_correction {k : ℕ} (S : AugmentedState k)
    (g : Fin 6 → ℝ) (τ s a : ℝ) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hs : 0 ≤ s)
    (ha : 0 ≤ a)
    (hcoeff : ∀ G : CoefficientSpace k,
      τ * coefficientEuclideanNorm G ≤ coefficientEuclideanNorm (originalUpperCoefficientPullback G g))
    (hlin : ∀ u : PhysicalSpace,
      s * physicalEuclideanNorm u ≤ physicalEuclideanNorm (originalUpperLinearMatrix g *ᵥ u))
    (hstop : ∀ u : PhysicalSpace,
      a * physicalEuclideanNorm u ^ 2 ≤
        augmentedStateNorm (augmentedOrbitDifferential k S (upperAffineTranslationCoordinates u)) ^ 2)
    (u : PhysicalSpace) :
    a * (τ * s)^2 * physicalEuclideanNorm u ^ 2 ≤
      augmentedStateNorm (augmentedOrbitDifferential k (augmentedPullback S g)
        (upperAffineTranslationCoordinates u)) ^ 2 := by
  let v := originalUpperLinearMatrix g *ᵥ u
  have hsource := hstop v
  rw [augmentedOrbit_translation_norm_sq] at hsource
  have hphase := hcoeff (directionalCoefficientMap k v S.1)
  have hphsq := (sq_le_sq₀ (mul_nonneg hτ (coefficientEuclideanNorm_nonneg _))
    (coefficientEuclideanNorm_nonneg _)).2 hphase
  have hlsq := (sq_le_sq₀ (mul_nonneg hs (physicalEuclideanNorm_nonneg _))
    (physicalEuclideanNorm_nonneg _)).2 (hlin u)
  have hτsq : τ^2 ≤ 1 := by nlinarith
  have hphys : τ^2 * physicalEuclideanNorm (S.2.2 *ᵥ v)^2 ≤
      physicalEuclideanNorm (S.2.2 *ᵥ v)^2 := by
    simpa using mul_le_mul_of_nonneg_right hτsq (sq_nonneg (physicalEuclideanNorm (S.2.2 *ᵥ v)))
  rw [augmentedOrbit_translation_norm_sq]
  change _ ≤ coefficientEuclideanNorm (directionalCoefficientMap k u
    (affineCoefficientMap k ![g 2, g 4, g 5] (originalUpperLinearMatrix g) S.1))^2 +
    physicalEuclideanNorm ((S.2.2 * originalUpperLinearMatrix g) *ᵥ u)^2
  rw [directionalCoefficient_affine_covariance, ← Matrix.mulVec_mulVec]
  change _ ≤ coefficientEuclideanNorm
    (originalUpperCoefficientPullback (directionalCoefficientMap k v S.1) g)^2 +
    physicalEuclideanNorm (S.2.2 *ᵥ v)^2
  calc
    a * (τ * s)^2 * physicalEuclideanNorm u ^ 2 =
        τ^2 * a * (s * physicalEuclideanNorm u)^2 := by ring
    _ ≤ τ^2 * a * physicalEuclideanNorm v ^ 2 :=
      mul_le_mul_of_nonneg_left hlsq (mul_nonneg (sq_nonneg τ) ha)
    _ ≤ τ^2 * (coefficientEuclideanNorm (directionalCoefficientMap k v S.1)^2 +
        physicalEuclideanNorm (S.2.2 *ᵥ v)^2) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hsource (sq_nonneg τ)
    _ ≤ _ := by
      rw [mul_add]
      apply add_le_add _ hphys
      simpa only [mul_pow] using hphsq

#print axioms translationStop_after_correction
#print axioms directionalCoefficient_affine_covariance
#print axioms outputMap_hasFDerivAt_zero
#print axioms outputMap_hasFDerivAt_selectedPivot
#print axioms contDiff_outputMap
#print axioms orbitOutputMap_fderiv_bodyMinor
#print axioms orbitOutputMap_fderiv_surjective

end PaperI.RegularCorrectionDerivative
