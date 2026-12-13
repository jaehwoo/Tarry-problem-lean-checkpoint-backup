import PaperILean.PaperIIPointwiseFrameComparison

/-! Paper II II439–II445. The actual ordered singular frames supply the
normalized coordinates used by the checked pointwise comparisons. -/

noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
open Matrix PaperI

namespace PaperII.FrameComparisonWhole
open PaperII.PointwiseFrameComparison

def frameMatrix (O : Mat) (d : PhysicalSpace) : Mat := O * diagonal d

def frameRatios (d : PhysicalSpace) : PhysicalSpace := ![d 0 / d 1, d 0 / d 2, d 1 / d 2]

def rotationCoordinates (M : Mat) : PhysicalSpace := ![M 0 1, M 0 2, M 1 2]

def rotationOutput (r u : PhysicalSpace) : Mat :=
  !![0, r 0 * u 0, r 1 * u 1; -(r 0 * u 0), 0, r 2 * u 2;
    -(r 1 * u 1), -(r 2 * u 2), 0]

private theorem orientation_unit (O : Mat) (hO : Oᵀ * O = 1) : IsUnit O.det := by
  have h := congrArg Matrix.det hO
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  exact isUnit_iff_ne_zero.mpr (by intro hz; rw [hz] at h; norm_num at h)

private theorem orientation_inverse (O : Mat) (hO : Oᵀ * O = 1) : O⁻¹ = Oᵀ := by
  have h := congrArg (fun X : Mat => X * O⁻¹) hO
  simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (orientation_unit O hO),
    Matrix.mul_one, Matrix.one_mul] using h.symm

private theorem orientation_right (O : Mat) (hO : Oᵀ * O = 1) : O * Oᵀ = 1 := by
  rw [← orientation_inverse O hO, Matrix.mul_nonsing_inv _ (orientation_unit O hO)]

private theorem frame_unit (O : Mat) (d : PhysicalSpace) (hO : Oᵀ * O = 1)
    (hd : ∀ i, 0 < d i) : IsUnit (frameMatrix O d).det := by
  rw [frameMatrix, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_three]
  exact (orientation_unit O hO).mul
    (((isUnit_iff_ne_zero.mpr (hd 0).ne').mul (isUnit_iff_ne_zero.mpr (hd 1).ne')).mul
      (isUnit_iff_ne_zero.mpr (hd 2).ne'))

private theorem ratio_bounds (d : PhysicalSpace) (hd : ∀ i, 0 < d i)
    (hd' : Monotone d) : ∀ i, 0 ≤ frameRatios d i ∧ frameRatios d i ≤ 1 := by
  intro i
  fin_cases i
  · exact ⟨div_nonneg (hd 0).le (hd 1).le, (div_le_one (hd 1)).2 (hd' (by decide : (0 : Fin 3) ≤ 1))⟩
  · exact ⟨div_nonneg (hd 0).le (hd 2).le, (div_le_one (hd 2)).2 (hd' (by decide : (0 : Fin 3) ≤ 2))⟩
  · exact ⟨div_nonneg (hd 1).le (hd 2).le, (div_le_one (hd 2)).2 (hd' (by decide : (1 : Fin 3) ≤ 2))⟩

private theorem diagonal_inverse (d : PhysicalSpace) (hd : ∀ i, 0 < d i) :
    (diagonal d)⁻¹ = diagonal (fun i => (d i)⁻¹) := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [(hd i).ne']
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

private theorem normalizedSkew_entry (O : Mat) (d : PhysicalSpace) (hO : Oᵀ * O = 1)
    (hd : ∀ i, 0 < d i) (W : Mat) (i j : Fin 3) :
    normalizedSkew (frameMatrix O d) W i j = (d i)⁻¹ * (Oᵀ * W * O) i j * d j := by
  rw [normalizedSkew, frameMatrix, Matrix.mul_inv_rev,
    orientation_inverse O hO, diagonal_inverse d hd]
  have he : (diagonal (fun i => (d i)⁻¹) * Oᵀ) * W * (O * diagonal d) =
      diagonal (fun i => (d i)⁻¹) * (Oᵀ * W * O) * diagonal d := by
    simp only [Matrix.mul_assoc]
  rw [he, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Every physical skew gives the literal matrices `N_r` and `Ω_r` of the
ordered normalized coordinates. -/
theorem normalized_skew_parameters (O : Mat) (d : PhysicalSpace) (hO : Oᵀ * O = 1)
    (hd : ∀ i, 0 < d i) (W : Mat) (hW : Wᵀ = -W) :
    let M := normalizedSkew (frameMatrix O d) W
    let u := rotationCoordinates M
    M = normalizedLinear (frameRatios d) u ∧
      Oᵀ * W * O = rotationOutput (frameRatios d) u := by
  dsimp only
  let N := Oᵀ * W * O
  have hN : Nᵀ = -N := by
    unfold N
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hW]
    simp [Matrix.mul_assoc]
  have hsk (i j : Fin 3) : N j i = -N i j :=
    congrArg (fun M : Mat => M i j) hN
  have hdiag (i : Fin 3) : N i i = 0 := by linarith [hsk i i]
  have hm (i j : Fin 3) : normalizedSkew (frameMatrix O d) W i j =
      (d i)⁻¹ * N i j * d j := normalizedSkew_entry O d hO hd W i j
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [normalizedLinear, frameRatios,
      rotationCoordinates, hm, hdiag]
    all_goals
      try first | rw [hsk 0 1] | rw [hsk 0 2] | rw [hsk 1 2]
      field_simp [(hd 0).ne', (hd 1).ne', (hd 2).ne']; ring
  · change N = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotationOutput, frameRatios,
      rotationCoordinates, hm, hdiag]
    all_goals
      try first | rw [hsk 0 1] | rw [hsk 0 2] | rw [hsk 1 2]
      field_simp [(hd 0).ne', (hd 1).ne', (hd 2).ne']; ring

private theorem rotationOutput_skew (r u : PhysicalSpace) :
    (rotationOutput r u)ᵀ = -rotationOutput r u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotationOutput]

private theorem physical_skew (O : Mat) (r u : PhysicalSpace) :
    (O * rotationOutput r u * Oᵀ)ᵀ = -(O * rotationOutput r u * Oᵀ) := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, rotationOutput_skew]
  simp [Matrix.mul_assoc]

private theorem rotationCoordinates_output_injective (d : PhysicalSpace) (hd : ∀ i, 0 < d i)
    {u u' : PhysicalSpace} (h : rotationOutput (frameRatios d) u =
      rotationOutput (frameRatios d) u') : u = u' := by
  have h01 := congrArg (fun M : Mat => M 0 1) h
  have h02 := congrArg (fun M : Mat => M 0 2) h
  have h12 := congrArg (fun M : Mat => M 1 2) h
  funext i
  fin_cases i
  · exact mul_left_cancel₀ (div_ne_zero (hd 0).ne' (hd 1).ne') h01
  · exact mul_left_cancel₀ (div_ne_zero (hd 0).ne' (hd 2).ne') h02
  · exact mul_left_cancel₀ (div_ne_zero (hd 1).ne' (hd 2).ne') h12

/-- Each normalized pair is realized by the physical translation and skew
of its frame. -/
theorem physical_direction_recovers_parameters (O : Mat) (d : PhysicalSpace)
    (hO : Oᵀ * O = 1) (hd : ∀ i, 0 < d i) (h u : PhysicalSpace) :
    let B := frameMatrix O d
    let W := O * rotationOutput (frameRatios d) u * Oᵀ
    let v := B *ᵥ h
    normalizedTranslation B v = h ∧ normalizedSkew B W = normalizedLinear (frameRatios d) u := by
  dsimp only
  constructor
  · rw [normalizedTranslation, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (frame_unit O d hO hd), Matrix.one_mulVec]
  · let W := O * rotationOutput (frameRatios d) u * Oᵀ
    have hW : Wᵀ = -W := physical_skew O _ u
    obtain ⟨hM, hN⟩ := normalized_skew_parameters O d hO hd W hW
    have hO' : Oᵀ * W * O = rotationOutput (frameRatios d) u := by
      dsimp [W]
      calc
        Oᵀ * (O * rotationOutput (frameRatios d) u * Oᵀ) * O =
          (Oᵀ * O) * rotationOutput (frameRatios d) u * (Oᵀ * O) := by simp only [Matrix.mul_assoc]
        _ = _ := by simp [hO]
    have hu := rotationCoordinates_output_injective d hd (hN.symm.trans hO')
    rw [hu] at hM
    exact hM

private theorem dotProduct_self_eq_sq (u : PhysicalSpace) :
    u ⬝ᵥ u = physicalEuclideanNorm u ^ 2 := by
  rw [physicalEuclideanNorm, coordinateL2Norm_sq, dotProduct]
  simp only [pow_two]

private theorem frame_preserves_euclidean_norm (O : Mat) (hO : Oᵀ * O = 1)
    (u : PhysicalSpace) : physicalEuclideanNorm (O *ᵥ u) = physicalEuclideanNorm u := by
  apply (sq_eq_sq₀ (physicalEuclideanNorm_nonneg _) (physicalEuclideanNorm_nonneg _)).mp
  rw [← dotProduct_self_eq_sq, ← dotProduct_self_eq_sq, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hO, Matrix.one_mulVec]

private theorem matrixHS_sq_trace (T : Mat) : matrixHS T ^ 2 = Matrix.trace (T * Tᵀ) := by
  rw [matrixHS_sq, Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, pow_two]

private theorem frame_preserves_skew_norm (O : Mat) (hO : Oᵀ * O = 1) (W : Mat) :
    matrixHS (Oᵀ * W * O) = matrixHS W := by
  apply (sq_eq_sq₀ (matrixHS_nonneg _) (matrixHS_nonneg _)).mp
  rw [matrixHS_sq_trace, matrixHS_sq_trace, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  have hOO := orientation_right O hO
  have h : (Oᵀ * W * O) * (Oᵀ * (Wᵀ * O)) = Oᵀ * (W * (O * Oᵀ) * Wᵀ) * O := by
    simp only [Matrix.mul_assoc]
  rw [h, hOO, Matrix.mul_one, Matrix.trace_mul_cycle, hOO, Matrix.one_mul]

private theorem physical_output_shapes (O : Mat) (d : PhysicalSpace) (hO : Oᵀ * O = 1)
    (hd : ∀ i, 0 < d i) (v : PhysicalSpace) (W : Mat) (hW : Wᵀ = -W) :
    let h := normalizedTranslation (frameMatrix O d) v
    let u := rotationCoordinates (normalizedSkew (frameMatrix O d) W)
    physicalEuclideanNorm (diagonal d *ᵥ h) = physicalEuclideanNorm v ∧
      matrixHS (rotationOutput (frameRatios d) u) = matrixHS W := by
  dsimp only
  obtain ⟨_, hrot⟩ := normalized_skew_parameters O d hO hd W hW
  constructor
  · have ht : frameMatrix O d *ᵥ normalizedTranslation (frameMatrix O d) v = v := by
      rw [normalizedTranslation, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (frame_unit O d hO hd), Matrix.one_mulVec]
    calc
      _ = physicalEuclideanNorm (O *ᵥ (diagonal d *ᵥ normalizedTranslation (frameMatrix O d) v)) :=
        (frame_preserves_euclidean_norm O hO _).symm
      _ = _ := by rw [Matrix.mulVec_mulVec, ← frameMatrix, ht]
  · rw [← hrot, frame_preserves_skew_norm O hO W]

def normalizedFieldJet (P : CoefficientSpace 3) (c : PhysicalSpace)
    (O : Mat) (d h u : PhysicalSpace) : CoefficientSpace 3 :=
  affineFieldCoefficientMap 3 h (normalizedLinear (frameRatios d) u)
    (affineCoefficientMap 3 c (frameMatrix O d) P)

def fullSizeAt (P : CoefficientSpace 3) (c : PhysicalSpace)
    (O : Mat) (d h u : PhysicalSpace) : ℝ :=
  fullOutputSize (normalizedFieldJet P c O d h u) (diagonal d *ᵥ h)
    (rotationOutput (frameRatios d) u)

def higherSizeAt (P : CoefficientSpace 3) (c : PhysicalSpace)
    (O : Mat) (d h u : PhysicalSpace) : ℝ :=
  higherOutputSize (normalizedFieldJet P c O d h u) (rotationOutput (frameRatios d) u)

private theorem fullSizeAt_physical (P : CoefficientSpace 3) (c : PhysicalSpace)
    (O : Mat) (d h u v : PhysicalSpace) (W : Mat)
    (ht : physicalEuclideanNorm (diagonal d *ᵥ h) = physicalEuclideanNorm v)
    (hW : matrixHS (rotationOutput (frameRatios d) u) = matrixHS W) :
    fullSizeAt P c O d h u = fullOutputSize (normalizedFieldJet P c O d h u) v W := by
  simp only [fullSizeAt, fullOutputSize, ht, hW]

private theorem higherSizeAt_physical (P : CoefficientSpace 3) (c : PhysicalSpace)
    (O : Mat) (d h u : PhysicalSpace) (W : Mat)
    (hW : matrixHS (rotationOutput (frameRatios d) u) = matrixHS W) :
    higherSizeAt P c O d h u = higherOutputSize (normalizedFieldJet P c O d h u) W := by
  simp only [higherSizeAt, higherOutputSize, hW]

/-- II439–445 for both actual frame derivative norms. The constants depend
only on the bound for the relative matrix and its inverse. -/
theorem pointwise_comparison_exact_frame (A σ : ℝ) (hA : 1 ≤ A) (hσ : 0 ≤ σ)
    (P : CoefficientSpace 3) (c : PhysicalSpace) (O Oh : Mat) (d dh : PhysicalSpace)
    (hO : Oᵀ * O = 1) (hOh : Ohᵀ * Oh = 1)
    (hd : ∀ i, 0 < d i) (hdh : ∀ i, 0 < dh i) (hord : Monotone d) (hordh : Monotone dh)
    (hG : ‖(frameMatrix O d)⁻¹ * frameMatrix Oh dh‖ ≤ A)
    (hGi : ‖((frameMatrix O d)⁻¹ * frameMatrix Oh dh)⁻¹‖ ≤ A) :
    let a := 1 / ((18*A^2) * (27*A)^3)
    ((∀ h u, σ * normalizedInputSize h u ≤ fullSizeAt P c Oh dh h u) →
      ∀ h u, a * σ * normalizedInputSize h u ≤ fullSizeAt P c O d h u) ∧
    ((∀ h u, σ * normalizedInputSize h u ≤ higherSizeAt P c Oh dh h u) →
      ∀ h u, a * σ * normalizedInputSize h u ≤ higherSizeAt P c O d h u) := by
  dsimp only
  let B := frameMatrix O d
  let Bh := frameMatrix Oh dh
  let G := B⁻¹ * Bh
  let F := affineCoefficientMap 3 c B P
  have hB := frame_unit O d hO hd
  have hBh := frame_unit Oh dh hOh hdh
  have hg : IsUnit G.det := by
    unfold G
    rw [Matrix.det_mul]
    exact (Matrix.isUnit_nonsing_inv_det _ hB).mul hBh
  have hall (h u : PhysicalSpace) :
      ∃ hh uh : PhysicalSpace,
        (σ * normalizedInputSize hh uh ≤ fullSizeAt P c Oh dh hh uh →
          1 / ((18*A^2) * (27*A)^3) * σ * normalizedInputSize h u ≤ fullSizeAt P c O d h u) ∧
        (σ * normalizedInputSize hh uh ≤ higherSizeAt P c Oh dh hh uh →
          1 / ((18*A^2) * (27*A)^3) * σ * normalizedInputSize h u ≤ higherSizeAt P c O d h u) := by
    let v := B *ᵥ h
    let W := O * rotationOutput (frameRatios d) u * Oᵀ
    let hh := normalizedTranslation Bh v
    let uh := rotationCoordinates (normalizedSkew Bh W)
    have hW := physical_skew O (frameRatios d) u
    obtain ⟨hv, hM⟩ := physical_direction_recovers_parameters O d hO hd h u
    obtain ⟨hMh, _⟩ := normalized_skew_parameters Oh dh hOh hdh W hW
    obtain ⟨hBG, hvG, hMG⟩ := physical_variation_exchange B Bh hB v W
    change B * G = Bh at hBG
    change hh = G⁻¹ *ᵥ normalizedTranslation B v at hvG
    change normalizedSkew Bh W = G⁻¹ * normalizedSkew B W * G at hMG
    rw [hv] at hvG
    rw [hM, hMh] at hMG
    have ht : G *ᵥ hh = h := by
      rw [hvG, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hg, Matrix.one_mulVec]
    have hlin : G * normalizedLinear (frameRatios dh) uh = normalizedLinear (frameRatios d) u * G := by
      rw [hMG, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hg]
    have hlin' : normalizedLinear (frameRatios d) u =
        G * normalizedLinear (frameRatios dh) uh * G⁻¹ := by
      rw [hlin, Matrix.mul_nonsing_inv_cancel_right _ _ hg]
    have hFh : affineCoefficientMap 3 c Bh P = affineCoefficientMap 3 0 G F := by
      rw [← hBG]
      exact same_center_coefficients B G c P
    obtain ⟨hvh, hWh⟩ := physical_output_shapes Oh dh hOh hdh v W hW
    change physicalEuclideanNorm (diagonal dh *ᵥ hh) = physicalEuclideanNorm v at hvh
    change matrixHS (rotationOutput (frameRatios dh) uh) = matrixHS W at hWh
    have hv' : physicalEuclideanNorm (diagonal d *ᵥ h) = physicalEuclideanNorm v := by
      exact (frame_preserves_euclidean_norm O hO _).symm.trans (by rw [Matrix.mulVec_mulVec]; rfl)
    have hW' : matrixHS (rotationOutput (frameRatios d) u) = matrixHS W := by
      have he : Oᵀ * W * O = rotationOutput (frameRatios d) u := by
        unfold W
        calc
          _ = (Oᵀ * O) * rotationOutput (frameRatios d) u * (Oᵀ * O) := by simp only [Matrix.mul_assoc]
          _ = _ := by simp [hO]
      rw [← he, frame_preserves_skew_norm O hO W]
    have hJet : normalizedFieldJet P c Oh dh hh uh =
        affineFieldCoefficientMap 3 hh (normalizedLinear (frameRatios dh) uh)
          (affineCoefficientMap 3 0 G F) := by
      unfold normalizedFieldJet
      rw [hFh]
    refine ⟨hh, uh, ?_⟩
    rw [fullSizeAt_physical P c Oh dh hh uh v W hvh hWh,
      fullSizeAt_physical P c O d h u v W hv' hW',
      higherSizeAt_physical P c Oh dh hh uh W hWh,
      higherSizeAt_physical P c O d h u W hW', hJet]
    exact pointwise_reference_transfer_given_coordinates A σ hA hσ G G⁻¹ hG hGi F v W
      h hh u uh (frameRatios d) (frameRatios dh) ht hlin' hlin
      (ratio_bounds d hd hord) (ratio_bounds dh hdh hordh)
  constructor
  · intro HH h u
    obtain ⟨hh, uh, hf, _⟩ := hall h u
    exact hf (HH hh uh)
  · intro HH h u
    obtain ⟨hh, uh, _, hf⟩ := hall h u
    exact hf (HH hh uh)

def normalizedInputL2 (h u : PhysicalSpace) : ℝ :=
  coordinateL2Norm (![physicalEuclideanNorm h, physicalEuclideanNorm u] : Fin 2 → ℝ)

def fullL2At (P : CoefficientSpace 3) (c : PhysicalSpace)
    (O : Mat) (d h u : PhysicalSpace) : ℝ :=
  let T := normalizedFieldJet P c O d h u
  coordinateL2Norm (![jetSize 0 T, jetSize 1 T, jetSize 2 T,
    physicalEuclideanNorm (diagonal d *ᵥ h), matrixHS (rotationOutput (frameRatios d) u)] : Fin 5 → ℝ)

def higherL2At (P : CoefficientSpace 3) (c : PhysicalSpace)
    (O : Mat) (d h u : PhysicalSpace) : ℝ :=
  let T := normalizedFieldJet P c O d h u
  coordinateL2Norm (![jetSize 1 T, jetSize 2 T, matrixHS (rotationOutput (frameRatios d) u)] : Fin 3 → ℝ)

private theorem coordinateL2_le_sum {n : ℕ} (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) :
    coordinateL2Norm f ≤ ∑ i, f i := by
  apply (sq_le_sq₀ (coordinateL2Norm_nonneg f) (Finset.sum_nonneg fun i _ => hf i)).mp
  rw [coordinateL2Norm_sq, pow_two, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [pow_two]
  apply mul_le_mul_of_nonneg_left _ (hf i)
  exact Finset.single_le_sum (f := f) (fun j _ => hf j) (Finset.mem_univ i)

private theorem sum_le_mul_coordinateL2 {n : ℕ} (f : Fin n → ℝ) :
    ∑ i, f i ≤ (n : ℝ) * coordinateL2Norm f := by
  calc
    _ ≤ ∑ _ : Fin n, coordinateL2Norm f := by
      apply Finset.sum_le_sum
      intro i _
      have hh : |f i| ≤ coordinateL2Norm f := by
        apply (sq_le_sq₀ (abs_nonneg _) (coordinateL2Norm_nonneg _)).mp
        rw [sq_abs, coordinateL2Norm_sq]
        exact Finset.single_le_sum (f := fun j => f j ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      exact (le_abs_self _).trans hh
    _ = _ := by simp

private theorem inputL2_bound (h u : PhysicalSpace) :
    normalizedInputL2 h u ≤ normalizedInputSize h u ∧
      normalizedInputSize h u ≤ 2 * normalizedInputL2 h u := by
  let f : Fin 2 → ℝ := ![physicalEuclideanNorm h, physicalEuclideanNorm u]
  have hf (i : Fin 2) : 0 ≤ f i := by
    fin_cases i <;> exact physicalEuclideanNorm_nonneg _
  constructor
  · simpa [f, normalizedInputL2, normalizedInputSize, Fin.sum_univ_two] using coordinateL2_le_sum f hf
  · simpa [f, normalizedInputL2, normalizedInputSize, Fin.sum_univ_two] using sum_le_mul_coordinateL2 f

private theorem fullL2_bound (P : CoefficientSpace 3) (c : PhysicalSpace)
    (O : Mat) (d h u : PhysicalSpace) :
    fullL2At P c O d h u ≤ fullSizeAt P c O d h u ∧
      fullSizeAt P c O d h u ≤ 5 * fullL2At P c O d h u := by
  let T := normalizedFieldJet P c O d h u
  let f : Fin 5 → ℝ := ![jetSize 0 T, jetSize 1 T, jetSize 2 T,
    physicalEuclideanNorm (diagonal d *ᵥ h), matrixHS (rotationOutput (frameRatios d) u)]
  have hf (i : Fin 5) : 0 ≤ f i := by
    fin_cases i
    · exact jetSize_nonneg 0 T
    · exact jetSize_nonneg 1 T
    · exact jetSize_nonneg 2 T
    · exact physicalEuclideanNorm_nonneg _
    · exact matrixHS_nonneg _
  have hs : ∑ i, f i = fullSizeAt P c O d h u := by
    simp [f, T, fullSizeAt, fullOutputSize, Fin.sum_univ_succ]
    ring
  constructor
  · change coordinateL2Norm f ≤ _
    exact (coordinateL2_le_sum f hf).trans_eq hs
  · change _ ≤ 5 * coordinateL2Norm f
    rw [← hs]
    exact sum_le_mul_coordinateL2 f

private theorem higherL2_bound (P : CoefficientSpace 3) (c : PhysicalSpace)
    (O : Mat) (d h u : PhysicalSpace) :
    higherL2At P c O d h u ≤ higherSizeAt P c O d h u ∧
      higherSizeAt P c O d h u ≤ 3 * higherL2At P c O d h u := by
  let T := normalizedFieldJet P c O d h u
  let f : Fin 3 → ℝ := ![jetSize 1 T, jetSize 2 T, matrixHS (rotationOutput (frameRatios d) u)]
  have hf (i : Fin 3) : 0 ≤ f i := by
    fin_cases i
    · exact jetSize_nonneg 1 T
    · exact jetSize_nonneg 2 T
    · exact matrixHS_nonneg _
  constructor
  · simpa [f, T, higherL2At, higherSizeAt, higherOutputSize, Fin.sum_univ_three] using
      coordinateL2_le_sum f hf
  · simpa [f, T, higherL2At, higherSizeAt, higherOutputSize, Fin.sum_univ_three] using
      sum_le_mul_coordinateL2 f

/-- The pointwise lower bound in the product-Euclidean norms on both the
normalized input and the actual full or higher derivative output. -/
theorem pointwise_comparison_exact_frame_l2 (A σ : ℝ) (hA : 1 ≤ A) (hσ : 0 ≤ σ)
    (P : CoefficientSpace 3) (c : PhysicalSpace) (O Oh : Mat) (d dh : PhysicalSpace)
    (hO : Oᵀ * O = 1) (hOh : Ohᵀ * Oh = 1)
    (hd : ∀ i, 0 < d i) (hdh : ∀ i, 0 < dh i) (hord : Monotone d) (hordh : Monotone dh)
    (hG : ‖(frameMatrix O d)⁻¹ * frameMatrix Oh dh‖ ≤ A)
    (hGi : ‖((frameMatrix O d)⁻¹ * frameMatrix Oh dh)⁻¹‖ ≤ A) :
    let a := 1 / ((18*A^2) * (27*A)^3)
    ((∀ h u, σ * normalizedInputL2 h u ≤ fullL2At P c Oh dh h u) →
      ∀ h u, (a / 10) * σ * normalizedInputL2 h u ≤ fullL2At P c O d h u) ∧
    ((∀ h u, σ * normalizedInputL2 h u ≤ higherL2At P c Oh dh h u) →
      ∀ h u, (a / 6) * σ * normalizedInputL2 h u ≤ higherL2At P c O d h u) := by
  let a : ℝ := 1 / ((18*A^2) * (27*A)^3)
  have hAa : 0 < A := by linarith
  have ha : 0 ≤ a := by unfold a; positivity
  have hs : 0 ≤ σ / 2 := by positivity
  obtain ⟨Hf, Hh⟩ := pointwise_comparison_exact_frame A (σ / 2) hA hs P c O Oh d dh
    hO hOh hd hdh hord hordh hG hGi
  have hInput (h u : PhysicalSpace) :
      (σ / 2) * normalizedInputSize h u ≤ σ * normalizedInputL2 h u := by
    have h := mul_le_mul_of_nonneg_left (inputL2_bound h u).2 hs
    linarith
  constructor
  · intro HH h u
    have H := Hf (fun hh uh => (hInput hh uh).trans
      ((HH hh uh).trans (fullL2_bound P c Oh dh hh uh).1)) h u
    change a * (σ / 2) * normalizedInputSize h u ≤ _ at H
    have hr := mul_le_mul_of_nonneg_left (inputL2_bound h u).1 (mul_nonneg ha hs)
    have hout := (hr.trans H).trans (fullL2_bound P c O d h u).2
    change (a / 10) * σ * normalizedInputL2 h u ≤ _
    linarith
  · intro HH h u
    have H := Hh (fun hh uh => (hInput hh uh).trans
      ((HH hh uh).trans (higherL2_bound P c Oh dh hh uh).1)) h u
    change a * (σ / 2) * normalizedInputSize h u ≤ _ at H
    have hr := mul_le_mul_of_nonneg_left (inputL2_bound h u).1 (mul_nonneg ha hs)
    have hout := (hr.trans H).trans (higherL2_bound P c O d h u).2
    change (a / 6) * σ * normalizedInputL2 h u ≤ _
    linarith

end PaperII.FrameComparisonWhole
