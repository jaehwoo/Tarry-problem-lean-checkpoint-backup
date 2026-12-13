import PaperILean.OriginalGaussActualRealRoot
import PaperILean.OriginalGaussSelectedRegularity
import PaperILean.OriginalNormalPhaseJetBounds

/-! I1305 small real neighborhoods on the actual selected branch. The
determinant and both rows of its Jacobian are retained. -/
noncomputable section
namespace PaperI
open Metric Set

private abbrev IntrinsicPlane := Fin 2 → ℝ

private theorem gaussMatrix_apply (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : M.det ≠ 0) (v : IntrinsicPlane) :
    originalGaussMatrixEquiv M hM v = M.mulVec v := rfl

private theorem gaussMatrix_symm_apply (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : M.det ≠ 0) (v : IntrinsicPlane) :
    (originalGaussMatrixEquiv M hM).symm v = M⁻¹.mulVec v := by
  apply (originalGaussMatrixEquiv M hM).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, gaussMatrix_apply, Matrix.mulVec_mulVec]
  rw [Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM), Matrix.one_mulVec]

theorem originalGauss_matrix_inverse_norm
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det ≠ 0)
    (J D : ℝ) (hJ : 0 ≤ J) (hD : 0 ≤ D)
    (hentry : ∀ i j, |M i j| ≤ J) (hdet : |M.det⁻¹| ≤ D) :
    ‖(originalGaussMatrixEquiv M hM).symm.toContinuousLinearMap‖ ≤ 2 * D * J := by
  have hb : 0 ≤ D * J := mul_nonneg hD hJ
  have hadj (i j : Fin 2) : |M.adjugate i j| ≤ J := by
    rw [Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j
    · exact hentry 1 1
    · change |-M 0 1| ≤ J
      simpa only [abs_neg] using hentry 0 1
    · change |-M 1 0| ≤ J
      simpa only [abs_neg] using hentry 1 0
    · exact hentry 0 0
  have hinv (i j : Fin 2) : |M⁻¹ i j| ≤ D * J := by
    have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
    rw [Matrix.nonsing_inv_apply M hu, Matrix.smul_apply, smul_eq_mul,
      Units.val_inv_eq_inv_val, hu.unit_spec, abs_mul]
    exact mul_le_mul hdet (hadj i j) (abs_nonneg _) hD
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖(originalGaussMatrixEquiv M hM).symm v‖ ≤ _
  rw [gaussMatrix_symm_apply, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two,Real.norm_eq_abs]
  calc
    _ ≤ |M⁻¹ i 0 * v 0| + |M⁻¹ i 1 * v 1| := abs_add _ _
    _ ≤ D * J * ‖v‖ + D * J * ‖v‖ := by
      simp only [abs_mul]
      exact add_le_add
        (mul_le_mul (hinv i 0) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0)
          (abs_nonneg _) hb)
        (mul_le_mul (hinv i 1) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 1)
          (abs_nonneg _) hb)
    _ = _ := by ring

theorem originalGauss_centered_jacobian_entries {k n : ℕ}
    (F : CoefficientSpace k) (H : ℝ)
    (hjet1 : ‖fderiv ℝ (originalNormalPhase F n) 0‖ ≤ H)
    (hjet2 : ‖fderiv ℝ (fderiv ℝ (originalNormalPhase F n)) 0‖ ≤ H) :
    ∀ i j, |originalGaussRootJacobian (originalGaussPhaseSlice (originalNormalPhase F n) 0)
      0 0 i j| ≤ H := by
  let G := originalNormalPhase F n
  have hnx : ‖(![1,0,0] : PhysicalSpace)‖ = 1 := by
    simpa using originalNormal_norm_normal 1
  have hny : ‖(![0,1,0] : PhysicalSpace)‖ = 1 := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
      intro i
      fin_cases i <;> norm_num
    · simpa using norm_le_pi_norm (![0,1,0] : PhysicalSpace) 1
  have hL (w : IntrinsicPlane) :
      fderiv ℝ (originalGaussPhaseSlice G 0) w ![0,1] =
        fderiv ℝ G ![w 0,w 1,0] ![0,1,0] := by
    have h := congrFun (originalGauss_phase_root_equations G 0 0 w
      ((originalNormalPhase_contDiff F n 2).differentiable (by norm_num)).differentiableAt) 1
    simpa only [zero_mul, add_zero,originalGaussRootEquations,Matrix.cons_val_one,
      Matrix.head_cons] using h
  have hEmbedding : HasFDerivAt (fun w : IntrinsicPlane => (![w 0,w 1,0] : PhysicalSpace))
      originalGaussXYEmbedding 0 := originalGaussXYEmbedding_hasFDerivAt 0 0
  have hG0 : (![ (0 : IntrinsicPlane) 0,(0 : IntrinsicPlane) 1,0] : PhysicalSpace) = 0 := by
    ext i
    fin_cases i <;> rfl
  have hNest : HasFDerivAt (fun w : IntrinsicPlane => fderiv ℝ (originalGaussPhaseSlice G 0) w ![0,1])
      (((fderiv ℝ (fderiv ℝ G) 0).comp originalGaussXYEmbedding).flip ![0,1,0]) 0 := by
    have hG : DifferentiableAt ℝ (fderiv ℝ G) (0 : PhysicalSpace) :=
      (((originalNormalPhase_contDiff F n 2).fderiv_right (m := 1) (by norm_num)).differentiable
        (by norm_num)).differentiableAt
    have hG' : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) 0)
        (![ (0 : IntrinsicPlane) 0,(0 : IntrinsicPlane) 1,0] : PhysicalSpace) := by
      rw [hG0]
      exact hG.hasFDerivAt
    have h := (hG'.comp 0 hEmbedding).clm_apply (hasFDerivAt_const ![0,1,0] 0)
    have he : (fun w : IntrinsicPlane => (fderiv ℝ G ![w 0,w 1,0]) ![0,1,0]) =
        fun w => fderiv ℝ (originalGaussPhaseSlice G 0) w ![0,1] := (funext hL).symm
    change HasFDerivAt (fun w : IntrinsicPlane => (fderiv ℝ G ![w 0,w 1,0]) ![0,1,0]) _ 0 at h
    rw [he] at h
    simpa only [ContinuousLinearMap.comp_zero,zero_add] using h
  intro i j
  fin_cases i <;> fin_cases j
  all_goals
    simp only [originalGaussRootJacobian,Matrix.of_apply,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.head_cons]
  · have h := originalGaussPhaseSlice_dx G 0 (0 : IntrinsicPlane)
      ((originalNormalPhase_contDiff F n 2).differentiable (by norm_num)).differentiableAt
    change |(fderiv ℝ (originalGaussPhaseSlice G 0) 0) ![1,0]| ≤ H
    rw [h,hG0]
    have hGx : ‖(fderiv ℝ G 0) ![1,0,0]‖ ≤ H := by
      apply ((fderiv ℝ G 0).le_opNorm ![1,0,0]).trans
      simpa only [hnx,mul_one] using hjet1
    simpa only [Real.norm_eq_abs] using hGx
  · change |(fderiv ℝ (originalGaussPhaseSlice G 0) 0) ![0,1]| ≤ H
    rw [hL,hG0]
    have hGy : ‖(fderiv ℝ G 0) ![0,1,0]‖ ≤ H := by
      apply ((fderiv ℝ G 0).le_opNorm ![0,1,0]).trans
      simpa only [hny,mul_one] using hjet1
    simpa only [Real.norm_eq_abs] using hGy
  · change |(fderiv ℝ (fun w : IntrinsicPlane =>
      fderiv ℝ (originalGaussPhaseSlice G 0) w ![0,1]) 0) ![1,0]| ≤ H
    rw [hNest.fderiv]
    have h := (fderiv ℝ (fderiv ℝ G) 0).le_opNorm ![1,0,0]
    simp only [ContinuousLinearMap.flip_apply,ContinuousLinearMap.comp_apply]
    have h0 : originalGaussXYEmbedding (![1,0] : IntrinsicPlane) = (![1,0,0] : PhysicalSpace) := by
      ext j
      fin_cases j <;> simp [originalGaussXYEmbedding]
    rw [h0]
    have hb := ((fderiv ℝ (fderiv ℝ G) 0) ![1,0,0]).le_opNorm ![0,1,0]
    rw [hny,mul_one,Real.norm_eq_abs] at hb
    rw [hnx,mul_one] at h
    exact hb.trans (h.trans hjet2)
  · change |(fderiv ℝ (fun w : IntrinsicPlane =>
      fderiv ℝ (originalGaussPhaseSlice G 0) w ![0,1]) 0) ![0,1]| ≤ H
    rw [hNest.fderiv]
    have h := (fderiv ℝ (fderiv ℝ G) 0).le_opNorm ![0,1,0]
    simp only [ContinuousLinearMap.flip_apply,ContinuousLinearMap.comp_apply]
    have h0 : originalGaussXYEmbedding (![0,1] : IntrinsicPlane) = (![0,1,0] : PhysicalSpace) := by
      ext j
      fin_cases j <;> simp [originalGaussXYEmbedding]
    rw [h0]
    have hb := ((fderiv ℝ (fderiv ℝ G) 0) ![0,1,0]).le_opNorm ![0,1,0]
    rw [hny,mul_one,Real.norm_eq_abs] at hb
    rw [hny,mul_one] at h
    exact hb.trans (h.trans hjet2)

theorem originalGauss_actual_pivot_inverse {k n : ℕ}
    (F : CoefficientSpace k) (H K κ r : ℝ) (hH : 1 ≤ H) (hK : 1 ≤ K)
    (hk : κ ≠ 0) (hr : r ≠ 0) (hκ : |κ⁻¹| ≤ K) (hrinv : |r⁻¹| ≤ K)
    (hjet1 : ‖fderiv ℝ (originalNormalPhase F n) 0‖ ≤ H)
    (hjet2 : ‖fderiv ℝ (fderiv ℝ (originalNormalPhase F n)) 0‖ ≤ H)
    (hdet : (originalGaussRootJacobian (originalGaussPhaseSlice (originalNormalPhase F n) 0)
      0 0).det = -κ^2 * r)
    (hzero : originalGaussParameterEquations F n (0,0) = 0) :
    ∃ A : IntrinsicPlane ≃L[ℝ] IntrinsicPlane,
      A.toContinuousLinearMap = fderiv ℝ (fun v => originalGaussParameterEquations F n (0,v)) 0 ∧
      ‖A.symm.toContinuousLinearMap‖ ≤ 2 * K^3 * H := by
  let J := originalGaussRootJacobian (originalGaussPhaseSlice (originalNormalPhase F n) 0) 0 0
  have hJ : J.det ≠ 0 := by
    change J.det = _ at hdet
    rw [hdet]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hk)) hr
  have hreg : (0 : IntrinsicPlane) ∈ originalGaussRegularRootSet F n 0 0 := by
    rw [originalGaussParameterEquations_apply] at hzero
    exact ⟨congrFun hzero 0, congrFun hzero 1, hJ⟩
  refine ⟨originalGaussMatrixEquiv J hJ,?_,?_⟩
  · exact (originalGaussParameterEquations_partial F n 0 0 hreg).fderiv.symm
  · apply originalGauss_matrix_inverse_norm J hJ H (K^3) (by linarith) (by positivity)
    · exact originalGauss_centered_jacobian_entries F H hjet1 hjet2
    · rw [show J.det = -κ^2 * r from hdet, mul_inv_rev, inv_neg, ← inv_pow, abs_mul, abs_neg,abs_pow]
      calc
        |r⁻¹| * |κ⁻¹|^2 ≤ K * K^2 := by gcongr
        _ = K^3 := by ring

private theorem gaussPiNorm_le_coeffNorm {k : ℕ} (F : CoefficientSpace k) :
    ‖F‖ ≤ coefficientEuclideanNorm F := by
  rw [pi_norm_le_iff_of_nonneg (coefficientEuclideanNorm_nonneg F)]
  intro i
  rw [Real.norm_eq_abs,coefficientEuclideanNorm]
  have h : (F i)^2 ≤ ∑ a, (F a)^2 :=
    Finset.single_le_sum (f := fun a => (F a)^2) (fun a _ => sq_nonneg (F a)) (Finset.mem_univ i)
  simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt h

/-- All source pivots and complete coefficient norm precede the real
radius. Holds for the two actual equations in a centered frame, for every
admitted normal order. The determinant identity is exposed as an input
at this interface. -/
theorem originalGauss_local_real_root_of_conditioned_pivots (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (m : ℕ), 2 ≤ m → m ≤ k / 2 →
      ∀ (F : CoefficientSpace k) (H K κ r : ℝ), 1 ≤ H → 1 ≤ K →
      coefficientEuclideanNorm F ≤ H →
      κ ≠ 0 → r ≠ 0 → |κ⁻¹| ≤ K → |r⁻¹| ≤ K →
      (originalGaussRootJacobian (originalGaussPhaseSlice (originalNormalPhase F (m-1)) 0)
        0 0).det = -κ^2 * r →
      originalGaussParameterEquations F (m-1) (0,0) = 0 →
      let B := 2 * K^3 * C * H
      let D := C * H
      let ρ := 1 / (4 * B * D)
      let η := ρ / (4 * B * D)
      ∃ b : IntrinsicPlane → IntrinsicPlane, b 0 = 0 ∧ ContinuousOn b (ball 0 η) ∧
        (∀ a ∈ ball (0 : IntrinsicPlane) η,
          originalGaussParameterEquations F (m-1) (a,b a) = 0 ∧
            ‖b a‖ ≤ 2 * B * D * ‖a‖ ∧ ‖b a‖ ≤ ρ / 2) ∧
        ∀ a ∈ ball (0 : IntrinsicPlane) η, ∀ w ∈ closedBall (0 : IntrinsicPlane) ρ,
          originalGaussParameterEquations F (m-1) (a,w) = 0 → w = b a := by
  classical
  obtain ⟨C₀,hC₀,hjet⟩ := originalNormalPhase_uniform_jet_bound k {0} Bornology.isBounded_singleton
  choose C₁ hC₁ hQ using originalGauss_actual_parameter_bounds k
  let C : ℝ := max C₀ (Finset.sup' (Finset.range (k+1))
    (Finset.nonempty_range_succ) C₁)
  refine ⟨C,hC₀.trans (le_max_left _ _),?_⟩
  intro m hm hmk F H K κ r hH hK hF hk hr hκ hir hdet hzero
  have hmle : m ≤ k := hmk.trans (Nat.div_le_self k 2)
  have hmr : m-1+2 ≤ k := by omega
  have hc : 1 ≤ C := hC₀.trans (le_max_left _ _)
  have hCD : 1 ≤ C * H := one_le_mul_of_one_le_of_one_le hc hH
  have hB : 1 ≤ 2 * K^3 * C * H := by
    have hk3 := one_le_pow₀ (n := 3) hK
    calc
      1 ≤ K^3 * (C * H) := one_le_mul_of_one_le_of_one_le hk3 hCD
      _ ≤ 2 * K^3 * C * H := by nlinarith
  have hFC : C₀ * coefficientEuclideanNorm F ≤ C * H :=
    mul_le_mul (le_max_left _ _) hF (coefficientEuclideanNorm_nonneg _) (by positivity)
  have hjet₁ : ‖fderiv ℝ (originalNormalPhase F (m-1)) 0‖ ≤ C * H := by
    rw [originalNormal_fderiv_norm_eq_iterated]
    exact (hjet F 0 (mem_singleton _) (m-1) 1 (by omega)).trans hFC
  have hjet₂ : ‖fderiv ℝ (fderiv ℝ (originalNormalPhase F (m-1))) 0‖ ≤ C * H := by
    rw [originalNormal_second_norm_eq_iterated]
    exact (hjet F 0 (mem_singleton _) (m-1) 2 hmr).trans hFC
  obtain ⟨A,hA,hAb⟩ := originalGauss_actual_pivot_inverse F (C*H) K κ r
    hCD hK hk hr hκ hir hjet₁ hjet₂ hdet hzero
  have hAb' : ‖A.symm.toContinuousLinearMap‖ ≤ 2 * K^3 * C * H := by
    simpa only [mul_assoc] using hAb
  have hC₁C : C₁ (m-1) ≤ C :=
    (Finset.le_sup' C₁ (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
  have hnorm := (gaussPiNorm_le_coeffNorm F).trans hF
  apply originalGauss_anchored_real_root (originalGaussParameterEquations F (m-1)) A _ _
    hB hCD hAb' hzero
  · intro a w _ _
    exact ((originalGaussParameterEquations_contDiff F (m-1) 1).differentiable (by simp)).differentiableAt.comp
      w ((differentiableAt_const a).prodMk differentiableAt_id)
  · intro a w ha hw
    have hp : ‖(a,w)‖ ≤ 1 := by rw [Prod.norm_def,max_le_iff]; exact ⟨ha,hw⟩
    have h := (hQ (m-1) F H hH hnorm (0,0) (a,w) (by simp) hp).2
    rw [gaussParameterPartial_eq,gaussParameterPartial_eq,← hA] at h
    have hn : ‖((0,0) : IntrinsicPlane × IntrinsicPlane) - (a,w)‖ = max ‖a‖ ‖w‖ := by
      simp only [Prod.mk_sub_mk,zero_sub,Prod.norm_def,norm_neg]
    rw [hn] at h
    exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_right hC₁C (by linarith))
      (max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)))
      ((norm_nonneg a).trans (le_max_left _ _)) (by positivity))
  · intro a b w ha hb hw
    have ha' : ‖(a,w)‖ ≤ 1 := by rw [Prod.norm_def,max_le_iff]; exact ⟨ha,hw⟩
    have hb' : ‖(b,w)‖ ≤ 1 := by rw [Prod.norm_def,max_le_iff]; exact ⟨hb,hw⟩
    have h := (hQ (m-1) F H hH hnorm (a,w) (b,w) ha' hb').1
    rw [show ‖(a,w) - (b,w)‖ = ‖a-b‖ by simp [Prod.norm_def,max_eq_left (norm_nonneg (a-b))]] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁C (by linarith))
      (norm_nonneg _))

end PaperI
