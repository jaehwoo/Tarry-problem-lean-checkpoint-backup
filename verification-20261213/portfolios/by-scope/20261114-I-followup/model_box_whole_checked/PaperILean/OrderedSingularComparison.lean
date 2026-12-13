import PaperILean.FrameSingularDecomposition
import PaperILean.FrameComparisonComposition
import PaperILean.TensorFrameBounds

/-! I449,464: ordered singular values under pointwise transpose-action bounds.
The definitions of `PositiveFrame` and `HasFrameSingularValues` are unchanged.
The middle ordered value is proved by an explicit intersection of two planes,
not inferred from endpoint bounds. Repeated singular values and either zero
coefficient in the plane equation are allowed. This expands the standard
singular-value comparison implicit in the manuscript; the right-frame
specialization is provided separately. -/
noncomputable section
open scoped BigOperators Matrix Matrix.L2OpNorm
namespace PaperI

theorem orderedComparison_diagonal_upper (d : Fin 3 → ℝ) (v : PhysicalSpace)
    (E : ℝ) (hE : 0 ≤ E) (hd : ∀ i, 0 ≤ d i)
    (hv : ∀ i, v i = 0 ∨ d i ≤ E) :
    physicalEuclideanNorm (Matrix.diagonal d *ᵥ v) ≤ E * physicalEuclideanNorm v := by
  have hsum : ∑ i, (d i * v i)^2 ≤ ∑ i, (E * v i)^2 := by
    apply Finset.sum_le_sum
    intro i _
    rcases hv i with hi | hi
    · simp [hi]
    · have hsq : (d i)^2 ≤ E^2 := sq_le_sq₀ (hd i) hE |>.2 hi
      simpa only [mul_pow] using mul_le_mul_of_nonneg_right hsq (sq_nonneg (v i))
  calc
    physicalEuclideanNorm (Matrix.diagonal d *ᵥ v) ≤
        physicalEuclideanNorm (E • v) := by
      unfold physicalEuclideanNorm coordinateL2Norm
      simpa only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] using
        Real.sqrt_le_sqrt hsum
    _ = E * physicalEuclideanNorm v := by
      rw [physicalEuclideanNorm_smul, abs_of_nonneg hE]

theorem orderedComparison_diagonal_lower (d : Fin 3 → ℝ) (v : PhysicalSpace)
    (E : ℝ) (hE : 0 ≤ E) (hd : ∀ i, 0 ≤ d i)
    (hv : ∀ i, v i = 0 ∨ E ≤ d i) :
    E * physicalEuclideanNorm v ≤ physicalEuclideanNorm (Matrix.diagonal d *ᵥ v) := by
  have hsum : ∑ i, (E * v i)^2 ≤ ∑ i, (d i * v i)^2 := by
    apply Finset.sum_le_sum
    intro i _
    rcases hv i with hi | hi
    · simp [hi]
    · have hsq : E^2 ≤ (d i)^2 := sq_le_sq₀ hE (hd i) |>.2 hi
      simpa only [mul_pow] using mul_le_mul_of_nonneg_right hsq (sq_nonneg (v i))
  calc
    E * physicalEuclideanNorm v = physicalEuclideanNorm (E • v) := by
      rw [physicalEuclideanNorm_smul, abs_of_nonneg hE]
    _ ≤ physicalEuclideanNorm (Matrix.diagonal d *ᵥ v) := by
      unfold physicalEuclideanNorm coordinateL2Norm
      simpa only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] using
        Real.sqrt_le_sqrt hsum

theorem orderedComparison_norm_pos {v : PhysicalSpace} (hv : v ≠ 0) :
    0 < physicalEuclideanNorm v := by
  rw [physicalEuclideanNorm, coordinateL2Norm_eq_norm]
  apply norm_pos_iff.mpr
  intro h
  apply hv
  exact (WithLp.linearEquiv 2 ℝ PhysicalSpace).symm.injective (by simpa using h)

theorem orderedComparison_middle_direction (Q : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ v : PhysicalSpace, v ≠ 0 ∧ v 0 = 0 ∧ (Q *ᵥ v) 2 = 0 := by
  by_cases h1 : Q 2 1 = 0
  · refine ⟨Pi.single 1 1, ?_, by simp, ?_⟩
    · intro h
      have h' := congrFun h 1
      norm_num at h'
    · simpa only [Matrix.mulVec_single_one] using h1
  · refine ⟨![0, Q 2 2, -Q 2 1], ?_, rfl, ?_⟩
    · intro h
      have h' := congrFun h 2
      change -Q 2 1 = 0 at h'
      rw [neg_eq_zero] at h'
      exact h1 h'
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring

theorem orderedComparison_flag_direction (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q * Qᵀ = 1) (i : Fin 3) :
    ∃ v : PhysicalSpace, v ≠ 0 ∧
      (∀ j, v j = 0 ∨ i ≤ j) ∧ (∀ j, (Q *ᵥ v) j = 0 ∨ j ≤ i) := by
  fin_cases i
  · let v : PhysicalSpace := Qᵀ *ᵥ Pi.single 0 1
    have hQv : Q *ᵥ v = Pi.single 0 1 := by
      simp only [v, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
    refine ⟨v, ?_, fun j => Or.inr (Fin.zero_le j), ?_⟩
    · intro hv
      have h := congrFun hQv 0
      simp [hv] at h
    · intro j
      rw [hQv]
      fin_cases j <;> simp
  · obtain ⟨v, hv, h0, h2⟩ := orderedComparison_middle_direction Q
    refine ⟨v, hv, ?_, ?_⟩
    · intro j
      fin_cases j
      · exact Or.inl h0
      · exact Or.inr (by decide)
      · exact Or.inr (by decide)
    · intro j
      fin_cases j
      · exact Or.inr (by decide)
      · exact Or.inr (by decide)
      · exact Or.inl h2
  · refine ⟨Pi.single 2 1, ?_, ?_, ?_⟩
    · intro h
      have h' := congrFun h 2
      norm_num at h'
    · intro j
      fin_cases j <;> simp
    · intro j
      exact Or.inr (Fin.le_last j)

theorem orderedComparison_diagonal (e f : Fin 3 → ℝ)
    (he : ∀ i, 0 ≤ e i) (hf : ∀ i, 0 ≤ f i)
    (hme : Monotone e) (hmf : Monotone f)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q * Qᵀ = 1)
    (L : ℝ) (hL : 0 ≤ L)
    (hbound : ∀ v : PhysicalSpace,
      physicalEuclideanNorm (Matrix.diagonal f *ᵥ v) ≤
        L * physicalEuclideanNorm (Matrix.diagonal e *ᵥ (Q *ᵥ v))) :
    ∀ i, f i ≤ L * e i := by
  intro i
  obtain ⟨v, hv, hvf, hve⟩ := orderedComparison_flag_direction Q hQ i
  have hf' := orderedComparison_diagonal_lower f v (f i) (hf i) hf
    (fun j => (hvf j).imp_right (fun hij => hmf hij))
  have he' := orderedComparison_diagonal_upper e (Q *ᵥ v) (e i) (he i) he
    (fun j => (hve j).imp_right (fun hij => hme hij))
  rw [physicalEuclideanNorm_mulVec_orthogonal Q hQ v] at he'
  have h := hf'.trans ((hbound v).trans (mul_le_mul_of_nonneg_left he' hL))
  rw [← mul_assoc] at h
  exact le_of_mul_le_mul_right h (orderedComparison_norm_pos hv)

theorem orderedComparison_monotone (e : Fin 3 → ℝ)
    (h01 : e 0 ≤ e 1) (h12 : e 1 ≤ e 2) : Monotone e := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all
  exact h01.trans h12

theorem orderedComparison_transpose_norm_svd (B : PositiveFrame)
    (e : Fin 3 → ℝ) (O V : rotationGroup3)
    (hB : B.val = rotationMatrix O * Matrix.diagonal e * (rotationMatrix V)ᵀ)
    (u : PhysicalSpace) :
    physicalEuclideanNorm (B.valᵀ *ᵥ u) =
      physicalEuclideanNorm (Matrix.diagonal e *ᵥ ((rotationMatrix O)ᵀ *ᵥ u)) := by
  simp only [hB, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, ← Matrix.mulVec_mulVec,
    physicalEuclideanNorm_mulVec_orthogonal (rotationMatrix V) (rotationMatrix_orthogonal V)]

theorem ordered_frame_singular_values_le_of_transpose_norm
    (B C : PositiveFrame) (e f : Fin 3 → ℝ)
    (he : HasFrameSingularValues B e) (hf : HasFrameSingularValues C f)
    (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2)
    (hf01 : f 0 ≤ f 1) (hf12 : f 1 ≤ f 2)
    (L : ℝ) (hL : 0 ≤ L)
    (hbound : ∀ u : PhysicalSpace,
      physicalEuclideanNorm (C.valᵀ *ᵥ u) ≤ L * physicalEuclideanNorm (B.valᵀ *ᵥ u)) :
    ∀ i, f i ≤ L * e i := by
  obtain ⟨OB, VB, hB⟩ := frame_specialOrthogonal_singular_decomposition B e he
  obtain ⟨OC, VC, hC⟩ := frame_specialOrthogonal_singular_decomposition C f hf
  let Q := (rotationMatrix OB)ᵀ * rotationMatrix OC
  have hOBt : (rotationMatrix OB)ᵀ * rotationMatrix OB = 1 :=
    Matrix.mul_eq_one_comm.mp (rotationMatrix_orthogonal OB)
  have hOCt : (rotationMatrix OC)ᵀ * rotationMatrix OC = 1 :=
    Matrix.mul_eq_one_comm.mp (rotationMatrix_orthogonal OC)
  have hQ : Q * Qᵀ = 1 := by
    calc
      Q * Qᵀ = (rotationMatrix OB)ᵀ *
          (rotationMatrix OC * (rotationMatrix OC)ᵀ) * rotationMatrix OB := by
        simp only [Q, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [rotationMatrix_orthogonal, Matrix.mul_one, hOBt]
  apply orderedComparison_diagonal e f
    (fun i => (hasFrameSingularValues_pos B e he i).le)
    (fun i => (hasFrameSingularValues_pos C f hf i).le)
    (orderedComparison_monotone e he01 he12) (orderedComparison_monotone f hf01 hf12)
    Q hQ L hL
  intro v
  have h := hbound (rotationMatrix OC *ᵥ v)
  rw [orderedComparison_transpose_norm_svd C f OC VC hC,
    orderedComparison_transpose_norm_svd B e OB VB hB] at h
  have hcv : (rotationMatrix OC)ᵀ *ᵥ (rotationMatrix OC *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, hOCt, Matrix.one_mulVec]
  rw [hcv] at h
  simpa only [Q, ← Matrix.mulVec_mulVec] using h

end PaperI

