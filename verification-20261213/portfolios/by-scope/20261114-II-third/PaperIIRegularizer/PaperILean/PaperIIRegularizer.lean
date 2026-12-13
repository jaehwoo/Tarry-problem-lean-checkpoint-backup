import PaperILean.SmoothMinimizingGram
import PaperILean.OriginalEigenvectorFrameBound
import PaperILean.MinimizerJetBounds
import PaperILean.PaperIIRankTwo
import PaperILean.FrameSingularDecomposition

/-! Paper II II237–258. This degree-three specialization uses Paper II's
regularization scale and the original normalized quadratic and cubic jets. -/

noncomputable section

namespace PaperII.Regularizer

open PaperI PaperII.RankTwo Matrix
open scoped BigOperators Matrix Matrix.L2OpNorm

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

/-- The regularization in II228, with the extra inverse factor (K^{-1}). -/
def cubicRegularization (CX C0 R K : ℝ) : ℝ :=
  K⁻¹ / (C0 * (sourceLogScale CX R)^2)

theorem cubicRegularization_pos (CX C0 R K : ℝ)
    (hCX : 2 ≤ CX) (hC0 : 2 ≤ C0) (hR : 2 ≤ R) (hK : 1 ≤ K) :
    0 < cubicRegularization CX C0 R K := by
  have hL := sourceLogScale_pos CX R hCX hR
  have hC : 0 < C0 := by linarith
  have hK' : 0 < K := by linarith
  unfold cubicRegularization
  positivity

private theorem cubicRegularization_scale_bound (CX C0 R K : ℝ)
    (hCX : 2 ≤ CX) (hC0 : 2 ≤ C0) (hR : 2 ≤ R) (hK : 1 ≤ K) :
    cubicRegularization CX C0 R K * sourceLogScale CX R ≤ (C0 * sourceLogScale CX 2)⁻¹ := by
  have hE : cubicRegularization CX C0 R K = K⁻¹ * sourceRegularization CX C0 R := by
    rw [cubicRegularization, sourceRegularization, div_eq_mul_inv]
  have hk1 : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK
  have hL := sourceLogScale_pos CX R hCX hR
  rw [hE, mul_assoc]
  have hS := mul_nonneg (sourceRegularization_pos CX C0 R hCX hC0 hR).le hL.le
  exact (mul_le_of_le_one_left hS hk1).trans (sourceRegularization_scale_bound CX C0 hCX hC0 R hR)

def normalizedQuadratic (F : CoefficientSpace 3) (c : PhysicalSpace) (B : Mat) :
    SymmetricTensor 2 :=
  ⟨affineJetTensor F c B 2, affineJetTensor_mem_symmetricTensor F c B 2⟩

def normalizedCubic (F : CoefficientSpace 3) (c : PhysicalSpace) (B : Mat) :
    SymmetricTensor 3 :=
  ⟨affineJetTensor F c B 3, affineJetTensor_mem_symmetricTensor F c B 3⟩

private theorem orders_two_three : Finset.Icc (2:ℕ) 3 = {2, 3} := by decide

/-- The actual optimizing functional is literally the five terms in II234. -/
theorem frameEnergy_eq_cubic (F : CoefficientSpace 3) (c : PhysicalSpace) (lam : ℝ)
    (B : PositiveFrame) :
    FrameEnergy F c lam B.val =
      (matrixFullHSNorm B.val)^2 + (tensorHSNorm (normalizedQuadratic F c B.val).val)^2 +
      (tensorHSNorm (normalizedCubic F c B.val).val)^2 -
      2*Real.log B.val.det + lam*(matrixFullHSNorm (CFC.log (B.val * B.valᵀ)))^2 := by
  rw [FrameEnergy, orders_two_three, Finset.sum_insert (by decide), Finset.sum_singleton,
    sourceMatrixLogEnergy_eq_fullHS]
  rw [normalizedQuadratic, normalizedCubic, tensorHSNorm_affineJetTensor, tensorHSNorm_affineJetTensor]
  ring

private theorem normalized_quadraticGram (Q : SymmetricTensor 2) :
    tensorContractionGram Q.val = quadraticMatrix Q * quadraticMatrix Q := by
  ext i j
  rw [tensorContractionGram_apply, Matrix.mul_apply]
  let equiv : (Fin 1 → Fin 3) ≃ Fin 3 := (Equiv.funUnique (Fin 1) (Fin 3))
  rw [← Equiv.sum_comp equiv.symm]
  apply Finset.sum_congr rfl
  intro k hk
  have hfun : equiv.symm k = fun _ => k := rfl
  have hm (u : Fin 3) : Fin.cons u (equiv.symm k) = ![u,k] := by
    funext l
    fin_cases l <;> simp [hfun]
  rw [hm i, hm j]
  have hs : quadraticEntry Q j k = quadraticEntry Q k j := by
    have hp := symmetricTensor_perm Q (fun l : Fin 2 => coordinateVector (![j,k] l))
      (Equiv.swap 0 1)
    rw [show (fun l : Fin 2 => coordinateVector (![j,k] l)) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) =
        (fun l : Fin 2 => coordinateVector (![k,j] l)) by
      funext l
      fin_cases l <;> simp [show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]] at hp
    exact hp.symm
  change quadraticEntry Q i k * quadraticEntry Q j k = quadraticEntry Q i k * quadraticEntry Q k j
  rw [hs]

private theorem normalized_cubicGram (C : SymmetricTensor 3) :
    tensorContractionGram C.val = cubicGram C := by
  ext i j
  rw [tensorContractionGram_apply]
  let equiv := finTwoArrowEquiv (Fin 3)
  rw [← Equiv.sum_comp equiv.symm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  have hm (u : Fin 3) : Fin.cons u (equiv.symm (k,l)) = ![u,k,l] := by
    funext a
    fin_cases a <;> rfl
  rw [hm i, hm j]
  rfl

private theorem weightedJet_eq_cubicMoment (F : CoefficientSpace 3) (c : PhysicalSpace)
    (B : Mat) :
    weightedJetContractionGram F c B =
      jetMoment (normalizedQuadratic F c B) (normalizedCubic F c B) := by
  rw [weightedJetContractionGram, orders_two_three, Finset.sum_insert (by decide), Finset.sum_singleton]
  change (2:ℝ) • tensorContractionGram (normalizedQuadratic F c B).val +
    (3:ℝ) • tensorContractionGram (normalizedCubic F c B).val = _
  rw [normalized_quadraticGram, normalized_cubicGram]
  rfl

/-- The exact first variation at an actual minimum, in Paper II tensor conventions. -/
theorem cubic_balance_of_minimum (F : CoefficientSpace 3) (c : PhysicalSpace) (lam : ℝ)
    (B : PositiveFrame)
    (hB : ∀ D : PositiveFrame, FrameEnergy F c lam B.val ≤ FrameEnergy F c lam D.val) :
    B.valᵀ * B.val + jetMoment (normalizedQuadratic F c B.val) (normalizedCubic F c B.val) +
      (2*lam) • CFC.log (B.valᵀ * B.val) = 1 := by
  rw [← weightedJet_eq_cubicMoment]
  exact frame_balance_of_minimum F c lam B hB

private theorem diagonal_mulVec_axis (d : Fin 3 → ℝ) (j : Fin 3) :
    Matrix.diagonal d *ᵥ (Pi.single j (1:ℝ) : PhysicalSpace) = d j • (Pi.single j (1:ℝ) : PhysicalSpace) := by
  rw [Matrix.diagonal_mulVec_single, mul_one]
  funext i
  by_cases h : i = j
  · subst i
    simp
  · simp [Pi.single_eq_of_ne h]

private theorem log_diagonal_positive (d : Fin 3 → ℝ) (hd : ∀ i, 0 < d i) :
    CFC.log (Matrix.diagonal (fun i => (d i)^2)) =
      Matrix.diagonal (fun i => Real.log ((d i)^2)) := by
  let D := Matrix.diagonal (fun i => (d i)^2)
  have hD : D.PosDef := Matrix.PosDef.diagonal (fun i => sq_pos_of_pos (hd i))
  ext i j
  let v : PhysicalSpace := Pi.single j 1
  have hv : D *ᵥ v = (d j)^2 • v := diagonal_mulVec_axis _ j
  have hlog := original_log_mulVec_of_eigenvector D hD v ((d j)^2) hv
  have hj := congrFun hlog i
  change (CFC.log D *ᵥ (Pi.single j (1:ℝ) : PhysicalSpace)) i =
    (Real.log ((d j)^2) • (Pi.single j (1:ℝ) : PhysicalSpace)) i at hj
  rw [Matrix.mulVec_single_one, Matrix.transpose_apply] at hj
  calc
    _ = _ := hj
    _ = _ := by
      by_cases h : i = j
      · subst i
        simp
      · simp [Matrix.diagonal_apply_ne _ h, Pi.single_eq_of_ne h]

def momentEntry (lam : ℝ) (d : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  1 - (d i)^2 - 2*lam*Real.log ((d i)^2)

private theorem ordered_scalar_gap (lam s t : ℝ) (hlam : 0 ≤ lam)
    (hs : 0 < s) (hst : s ≤ t) :
    (1-s^2-2*lam*Real.log (s^2)) - (1-t^2-2*lam*Real.log (t^2)) ≥
      2*lam*(1-(s/t)^2) := by
  have ht : 0 < t := hs.trans_le hst
  have hlog := Real.log_le_sub_one_of_pos (sq_pos_of_pos (div_pos hs ht))
  rw [div_pow, Real.log_div (sq_pos_of_pos hs).ne' (sq_pos_of_pos ht).ne', ← div_pow] at hlog
  have hscale := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2*lam by positivity)
  nlinarith only [hscale, pow_le_pow_left₀ hs.le hst 2]

/-- The ordered moment formula, stopping and gap in every positive ordered
right singular basis of an actual minimum. The hypotheses admit repeated
lengths and require no individual eigenvector choices. -/
theorem cubic_ordered_moment_of_minimum (F : CoefficientSpace 3) (c : PhysicalSpace)
    (lam : ℝ) (hlam : 0 ≤ lam) (B : PositiveFrame)
    (hB : ∀ D : PositiveFrame, FrameEnergy F c lam B.val ≤ FrameEnergy F c lam D.val)
    (d : Fin 3 → ℝ) (hd : ∀ i, 0 < d i) (hord : Monotone d)
    (hdiag : B.valᵀ * B.val = Matrix.diagonal (fun i => (d i)^2)) :
    (∀ i, d i ≤ 1) ∧
    jetMoment (normalizedQuadratic F c B.val) (normalizedCubic F c B.val) =
      Matrix.diagonal (momentEntry lam d) ∧
    (jetMoment (normalizedQuadratic F c B.val) (normalizedCubic F c B.val) +
      Matrix.diagonal (fun i => (d i)^2) - 1).PosSemidef ∧
    (∀ i j, i < j → momentEntry lam d i - momentEntry lam d j ≥
      2*lam*(1-(d i/d j)^2)) := by
  have hdu : ∀ i, d i ≤ 1 := by
    intro i
    let e : PhysicalSpace := Pi.single i 1
    have he : physicalEuclideanNorm e = 1 := physicalEuclideanNorm_single i
    have hei : (B.valᵀ * B.val) *ᵥ e = (d i)^2 • e := by
      rw [hdiag]
      exact diagonal_mulVec_axis _ i
    have hx := original_minimizing_eigenvalue_le_one F c lam hlam B hB e (d i) he hei
    nlinarith only [hx, hd i, sq_nonneg (d i - 1)]
  have hm := cubic_balance_of_minimum F c lam B hB
  rw [hdiag, log_diagonal_positive d hd] at hm
  let M := jetMoment (normalizedQuadratic F c B.val) (normalizedCubic F c B.val)
  change _ + M + _ = _ at hm
  have hform : M = Matrix.diagonal (momentEntry lam d) := by
    ext i j
    have h := congrArg (fun A : Mat => A i j) hm
    by_cases hij : i = j
    · subst j
      simp only [Matrix.add_apply, diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply_eq, momentEntry] at h ⊢
      linarith
    · simp only [Matrix.add_apply, diagonal_apply_ne _ hij, Matrix.smul_apply,
        smul_zero, Matrix.one_apply_ne hij, add_zero, zero_add] at h ⊢
      exact h
  refine ⟨hdu,hform,?_,?_⟩
  · rw [show jetMoment (normalizedQuadratic F c B.val) (normalizedCubic F c B.val) = M from rfl,
      hform]
    have hs : Matrix.diagonal (momentEntry lam d) + Matrix.diagonal (fun i => (d i)^2) - 1 =
        Matrix.diagonal (fun i => -(2*lam*Real.log ((d i)^2))) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [momentEntry]
        ring
      · simp [diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    rw [hs]
    apply Matrix.PosSemidef.diagonal
    intro i
    apply neg_nonneg.mpr
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    exact Real.log_nonpos (sq_nonneg _) (by simpa using pow_le_pow_left₀ (hd i).le (hdu i) 2)
  · intro i j hij
    exact ordered_scalar_gap lam (d i) (d j) hlam (hd i) (hord hij.le)

private theorem scalar_jet_bounds_of_weighted_sq (F : CoefficientSpace 3) (c : PhysicalSpace)
    (B : Mat) (W : ℝ) (hW : 0 ≤ W)
    (hw : ∑ r ∈ Finset.Icc (2:ℕ) 3, (r : ℝ) * (jetTensorHSNorm F c B r)^2 ≤ W) :
    tensorHSNorm (normalizedQuadratic F c B).val +
      tensorHSNorm (normalizedCubic F c B).val ≤ 4*(1+W) := by
  have h := jet_sum_le_of_weighted_square_bound F c B W hW hw
  rw [orders_two_three, Finset.sum_insert (by decide), Finset.sum_singleton] at h
  simpa only [normalizedQuadratic, normalizedCubic, tensorHSNorm_affineJetTensor,
    Nat.cast_ofNat, show (3:ℝ) + 1 = 4 by norm_num] using h

private theorem balance_error_of_log_bound (F : CoefficientSpace 3) (c : PhysicalSpace)
    (lam M : ℝ) (hlam : 0 ≤ lam) (B : PositiveFrame)
    (hB : ∀ D : PositiveFrame, FrameEnergy F c lam B.val ≤ FrameEnergy F c lam D.val)
    (hlog : ‖CFC.log (B.valᵀ * B.val)‖ ≤ M) :
    ‖jetMoment (normalizedQuadratic F c B.val) (normalizedCubic F c B.val) +
      B.valᵀ * B.val - 1‖ ≤ 2*lam*M := by
  have h := cubic_balance_of_minimum F c lam B hB
  have he : jetMoment (normalizedQuadratic F c B.val) (normalizedCubic F c B.val) +
      B.valᵀ * B.val - 1 = -((2*lam) • CFC.log (B.valᵀ * B.val)) := by
    rw [add_comm (jetMoment (normalizedQuadratic F c B.val) (normalizedCubic F c B.val)),
      ← h]
    abel
  rw [he, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hlog (by positivity)

/-- The uniform bounds at every attained minimum of the exact Paper II
energy. The lower bound holds in every unit direction, hence for the
smallest singular value. -/
theorem cubic_minimizer_uniform_bounds (X : Set PhysicalSpace) (hX : Bornology.IsBounded X)
    (CX C0 : ℝ) (hCX : 2 ≤ CX) (hC0 : 2 ≤ C0) :
    ∃ cX Cjet Cerror : ℝ, 0 < cX ∧ 0 < Cjet ∧ 0 < Cerror ∧
      ∀ (R K : ℝ), 2 ≤ R → 1 ≤ K → ∀ F : CoefficientSpace 3,
        coefficientEuclideanNorm F ≤ 2*R → ∀ c ∈ X, ∀ B : PositiveFrame,
          let lam := cubicRegularization CX C0 R K
          (∀ D : PositiveFrame, FrameEnergy F c lam B.val ≤ FrameEnergy F c lam D.val) →
          (∀ u : PhysicalSpace, (cX/R)*physicalEuclideanNorm u ≤ physicalEuclideanNorm (B.val *ᵥ u)) ∧
          ‖B.val‖ ≤ 1 ∧
          tensorHSNorm (normalizedQuadratic F c B.val).val +
            tensorHSNorm (normalizedCubic F c B.val).val ≤ Cjet ∧
          ‖jetMoment (normalizedQuadratic F c B.val) (normalizedCubic F c B.val) +
            B.valᵀ * B.val - 1‖ ≤ Cerror*lam*sourceLogScale CX R := by
  obtain ⟨cX,hcX,hLower⟩ := original_minimizing_frame_lower_bound 3 X hX
  obtain ⟨C,hC,hLog⟩ := minimizing_log_eigenvalues_bound 3 X hX CX hCX
  let W := 3 + 6*C*(C0 * sourceLogScale CX 2)⁻¹
  have hWs : 0 ≤ W := by
    have hC0p : 0 < C0 := by linarith
    have hpos := sourceLogScale_pos CX 2 hCX (by norm_num)
    dsimp [W]
    positivity
  refine ⟨cX,4*(1+W),2*C,hcX,by positivity,by positivity,?_⟩
  intro R K hR hK F hF c hc B lam hB
  have hlam : 0 < lam := cubicRegularization_pos CX C0 R K hCX hC0 hR hK
  have hL := sourceLogScale_pos CX R hCX hR
  have hscale := cubicRegularization_scale_bound CX C0 R K hCX hC0 hR hK
  have hlog := hLog R hR F hF c hc lam hlam.le B hB
  let A := B.valᵀ * B.val
  have hAp : A.PosDef := frame_rightGram_posDef B
  have hNorm : ‖CFC.log A‖ ≤ C*sourceLogScale CX R := by
    rw [← euclideanFrameOperatorNorm_eq_l2_opNorm]
    exact sourceMatrix_log_norm_le_of_eigenvalue_bounds A hAp _ (by positivity) hlog
  have hTrace := sourceMatrix_abs_trace_log_le_of_eigenvalue_bounds A hAp _ hlog
  have hw := minimizing_weightedJet_square_le_of_trace_log F c lam hlam.le B hB _ hTrace
  have hw' : ∑ r ∈ Finset.Icc (2:ℕ) 3, (r : ℝ) * (jetTensorHSNorm F c B.val r)^2 ≤ W := by
    refine hw.trans ?_
    dsimp [W]
    change lam*sourceLogScale CX R ≤ _ at hscale
    have hscaled := mul_le_mul_of_nonneg_left hscale (show 0 ≤ 6*C by positivity)
    linarith only [hscaled]
  refine ⟨hLower R hR F hF c hc lam hlam.le B hB,?_,
    scalar_jet_bounds_of_weighted_sq F c B.val W hWs hw',?_⟩
  · rw [← euclideanFrameOperatorNorm_eq_l2_opNorm]
    exact minimizing_euclideanFrameOperatorNorm_le_one F c lam hlam.le B hB
  · have h := balance_error_of_log_bound F c lam _ hlam.le B hB hNorm
    simpa only [mul_assoc, mul_left_comm] using h

private theorem singular_axis_norm (B : PositiveFrame) (d : Fin 3 → ℝ)
    (hd : ∀ i, 0 < d i)
    (hdiag : B.valᵀ * B.val = Matrix.diagonal (fun i => (d i)^2)) (i : Fin 3) :
    physicalEuclideanNorm (B.val *ᵥ Pi.single i 1) = d i := by
  let e : PhysicalSpace := Pi.single i 1
  have he : physicalEuclideanNorm e = 1 := physicalEuclideanNorm_single i
  have hei : (B.valᵀ * B.val) *ᵥ e = (d i)^2 • e := by
    rw [hdiag]
    exact diagonal_mulVec_axis _ i
  have hsq := original_unit_gram_eigenvector_physical_sq B.val e (d i) he hei
  exact (sq_eq_sq₀ (physicalEuclideanNorm_nonneg _) (hd i).le).mp hsq

private theorem actual_smallest_singular_value (B : PositiveFrame) (d : Fin 3 → ℝ)
    (hd : ∀ i, 0 < d i) (hord : Monotone d)
    (hdiag : B.valᵀ * B.val = Matrix.diagonal (fun i => (d i)^2)) :
    (∀ u : PhysicalSpace, d 0 * physicalEuclideanNorm u ≤ physicalEuclideanNorm (B.val *ᵥ u)) ∧
    physicalEuclideanNorm (B.val *ᵥ Pi.single 0 1) = d 0 := by
  constructor
  · intro u
    have hs : (d 0 * physicalEuclideanNorm u)^2 ≤ (physicalEuclideanNorm (B.val *ᵥ u))^2 := by
      rw [← rightGram_quadratic, hdiag, mul_pow, physicalEuclideanNorm_sq_eq_dotProduct,
        dotProduct, Finset.mul_sum, dotProduct]
      simp only [Matrix.mulVec_diagonal]
      apply Finset.sum_le_sum
      intro i hi
      have hd' : (d 0)^2 ≤ (d i)^2 :=
        pow_le_pow_left₀ (hd 0).le (hord (Fin.zero_le i)) 2
      nlinarith only [mul_le_mul_of_nonneg_right hd' (sq_nonneg (u i))]
    exact (sq_le_sq₀ (mul_nonneg (hd 0).le (physicalEuclideanNorm_nonneg _))
      (physicalEuclideanNorm_nonneg _)).mp hs
  · exact singular_axis_norm B d hd hdiag 0

private theorem order_three_from_adjacent (d : Fin 3 → ℝ)
    (h₀ : d 0 ≤ d 1) (h₁ : d 1 ≤ d 2) : Monotone d := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  fin_cases i
  · exact h₀
  · exact h₁


/-- The selected positive representative together with its genuinely ordered
right singular rotation, with no simple-spectrum restriction. -/
private theorem ordered_minimizing_representative (F : CoefficientSpace 3) (c : PhysicalSpace)
    (lam : ℝ) (hlam : 0 < lam) :
    ∃ (B : PositiveFrame) (d : Fin 3 → ℝ) (O : rotationGroup3),
      (∀ i, 0 < d i) ∧ Monotone d ∧ B.val = rotationMatrix O * Matrix.diagonal d ∧
      B.valᵀ * B.val = Matrix.diagonal (fun i => (d i)^2) ∧
      ∀ D : PositiveFrame, FrameEnergy F c lam B.val ≤ FrameEnergy F c lam D.val := by
  let B₀ := minimizingFrame F c lam hlam
  obtain ⟨d,hd,h₀,h₁,_,O,V,hS⟩ := exists_ordered_specialOrthogonal_singular_decomposition B₀
  let B : PositiveFrame := ⟨B₀.val * rotationMatrix V,
    positiveDet_right_specialOrthogonal _ _ B₀.property (rotationMatrix_det V)⟩
  have hB : B.val = rotationMatrix O * Matrix.diagonal d := by
    change B₀.val * rotationMatrix V = _
    rw [hS, Matrix.mul_assoc, (Matrix.mul_eq_one_comm.mp (rotationMatrix_orthogonal V)), Matrix.mul_one]
  have hdiag : B.valᵀ * B.val = Matrix.diagonal (fun i => (d i)^2) := by
    rw [hB, Matrix.transpose_mul, Matrix.diagonal_transpose]
    calc
      _ = Matrix.diagonal d * ((rotationMatrix O)ᵀ * rotationMatrix O) * Matrix.diagonal d := by
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [Matrix.mul_eq_one_comm.mp (rotationMatrix_orthogonal O), Matrix.mul_one,
          Matrix.diagonal_mul_diagonal]
        simp only [pow_two]
  refine ⟨B,d,O,hd,order_three_from_adjacent d h₀ h₁,hB,hdiag,?_⟩
  intro D
  change FrameEnergy F c lam (B₀.val * rotationMatrix V) ≤ FrameEnergy F c lam D.val
  rw [FrameEnergy_right_specialOrthogonal F c lam _ _ (rotationMatrix_orthogonal V)
    (rotationMatrix_det V)]
  exact minimizingFrame_is_minimum F c lam hlam D

/-- Paper II II237–258. For all annular and auxiliary parameters at the
source scales, the unique minimizing ellipsoid has a smooth Gram, and the
actual ordered representative satisfies the full balance, spectral and
higher-jet bounds, and the ordered moment stopping and gaps. -/
theorem existence_identity_and_bounded_jets (X : Set PhysicalSpace) (hX : Bornology.IsBounded X)
    (CX C0 : ℝ) (hCX : 2 ≤ CX) (hC0 : 2 ≤ C0) :
    ∃ cX Cjet Cerror : ℝ, 0 < cX ∧ 0 < Cjet ∧ 0 < Cerror ∧
      ∀ (R K : ℝ), 2 ≤ R → 1 ≤ K →
      ∃ (lam : ℝ) (hlam : 0 < lam),
        lam = K⁻¹/(C0*(Real.log (CX*R))^2) ∧
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (minimizingGram (k := 3) lam hlam) ∧
        ∀ (F : CoefficientSpace 3), coefficientEuclideanNorm F ≤ 2*R →
        ∀ c ∈ X,
          (∃! E : PositiveFrameEllipsoid, ∀ D : PositiveFrameEllipsoid,
            ellipsoidFrameEnergy F c lam E ≤ ellipsoidFrameEnergy F c lam D) ∧
          ∃ (B : PositiveFrame) (d : Fin 3 → ℝ) (O : rotationGroup3),
            let Q := normalizedQuadratic F c B.val
            let C := normalizedCubic F c B.val
            let M := jetMoment Q C
            let E := Matrix.diagonal (fun i => (d i)^2)
            (∀ D : PositiveFrame, FrameEnergy F c lam B.val ≤ FrameEnergy F c lam D.val) ∧
            minimizingGram lam hlam (F,c) = symmetricFrameGram B.val ∧
            (∀ B' : PositiveFrame,
              (∀ D : PositiveFrame, FrameEnergy F c lam B'.val ≤ FrameEnergy F c lam D.val) →
              ∃ U : Mat, U * Uᵀ = 1 ∧ U.det = 1 ∧ B'.val = B.val * U) ∧
            B.valᵀ * B.val + M + (2*lam) • CFC.log (B.valᵀ * B.val) = 1 ∧
            cX/R ≤ d 0 ∧ d 0 ≤ ‖B.val‖ ∧ ‖B.val‖ ≤ 1 ∧
            (∀ u : PhysicalSpace, d 0 * physicalEuclideanNorm u ≤ physicalEuclideanNorm (B.val *ᵥ u)) ∧
            physicalEuclideanNorm (B.val *ᵥ Pi.single 0 1) = d 0 ∧
            tensorHSNorm Q.val + tensorHSNorm C.val ≤ Cjet ∧
            ‖M + B.valᵀ * B.val - 1‖ ≤ Cerror*lam*Real.log (CX*R) ∧
            (∀ i, 0 < d i) ∧ (∀ i, d i ≤ 1) ∧ Monotone d ∧
            B.val = rotationMatrix O * Matrix.diagonal d ∧ B.valᵀ * B.val = E ∧
            M = Matrix.diagonal (momentEntry lam d) ∧ (M+E-1).PosSemidef ∧
            ∀ i j, i < j → momentEntry lam d i - momentEntry lam d j ≥
              2*lam*(1-(d i/d j)^2) := by
  obtain ⟨cX,Cjet,Cerror,hcX,hCjet,hCerror,hbound⟩ := cubic_minimizer_uniform_bounds X hX CX C0 hCX hC0
  refine ⟨cX,Cjet,Cerror,hcX,hCjet,hCerror,?_⟩
  intro R K hR hK
  let lam := cubicRegularization CX C0 R K
  have hlam : 0 < lam := cubicRegularization_pos CX C0 R K hCX hC0 hR hK
  refine ⟨lam,hlam,rfl,contDiff_infty_minimizingGram lam hlam,?_⟩
  intro F hF c hc
  refine ⟨existsUnique_ellipsoidFrameEnergy_minimum F c lam hlam,?_⟩
  obtain ⟨B,d,O,hd,hord,hB,hdiag,hmin⟩ := ordered_minimizing_representative F c lam hlam
  obtain ⟨hB0,hB1,hjet,herror⟩ := hbound R K hR hK F hF c hc B hmin
  obtain ⟨hdu,hM,hPSD,hgap⟩ := cubic_ordered_moment_of_minimum F c lam hlam.le B hmin d hd hord hdiag
  obtain ⟨hsmall,hsharp⟩ := actual_smallest_singular_value B d hd hord hdiag
  have hminD : cX/R ≤ d 0 := by
    have h := hB0 (Pi.single 0 1)
    rwa [physicalEuclideanNorm_single, mul_one, hsharp] at h
  have hnorm : d 0 ≤ ‖B.val‖ := by
    rw [← hsharp]
    have h := (euclideanFrameOperatorNorm_le_iff B.val ‖B.val‖ (norm_nonneg _)).mp
      (le_of_eq (euclideanFrameOperatorNorm_eq_l2_opNorm B.val)) (Pi.single 0 1)
    simpa only [physicalEuclideanNorm_single,mul_one] using h
  refine ⟨B,d,O,hmin,minimizingGram_eq_of_minimum F c lam hlam B hmin,?_,
    cubic_balance_of_minimum F c lam B hmin,hminD,hnorm,hB1,hsmall,hsharp,hjet,herror,
    hd,hdu,hord,hB,hdiag,hM,hPSD,hgap⟩
  intro B' hmin'
  exact (same_gram_iff_right_specialOrthogonal B B').mp
    (FrameEnergy_minimizers_same_gram F c lam hlam B B' hmin hmin')

end PaperII.Regularizer
