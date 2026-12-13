import PaperILean.OriginalGaussActualRealRoot
import PaperILean.OriginalGaussSelectedRegularity
import PaperILean.OriginalNormalPhaseJetBounds

/-! Quantitative persistence of the actual normal and Gauss pivots on a
centered polynomial neighborhood. Both possible signs are retained. -/
noncomputable section
namespace PaperI
open Set Metric
open scoped Topology

private abbrev TubePlane := Fin 2 → ℝ

private theorem gaussDerivative_member_regular {k n : ℕ} (F : CoefficientSpace k)
    (a w : TubePlane) (hQ : originalGaussParameterEquations F n (a,w) = 0)
    (hD : Function.Injective (gaussParameterPartial n (F,(a,w)))) :
    w ∈ originalGaussRegularRootSet F n (a 0) (a 1) := by
  let G := originalGaussPhaseSlice (originalNormalPhase F n) (a 1)
  let M := originalGaussRootJacobian G (a 0) w
  have hM (v : TubePlane) : gaussParameterPartial n (F,(a,w)) v = M.mulVec v := by
    have hP : (fun x => originalGaussParameterEquations F n (a,x)) =
        originalGaussRootEquations G (a 0) := rfl
    rw [gaussParameterPartial_eq,hP,
      (originalGaussRootEquations_hasFDerivAt G (a 0) w
        (originalGaussPhaseSlice_contDiffAt _ _ _ (originalNormalPhase_contDiff F n 2).contDiffAt)).fderiv]
    ext i
    rw [ContinuousLinearMap.pi_apply]
    have h := congrFun (originalGaussRootJacobian_mulVec G (a 0) w v) i
    fin_cases i <;> exact h.symm
  have hInj : Function.Injective M.mulVec := by
    intro u v huv
    apply hD
    rwa [hM,hM]
  have hdet := M.isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp hInj)
  rw [originalGaussParameterEquations_apply] at hQ
  exact ⟨congrFun hQ 0,congrFun hQ 1,isUnit_iff_ne_zero.mp hdet⟩

theorem originalGauss_regular_of_centered_derivative_margin {k n : ℕ}
    (F : CoefficientSpace k) (A : TubePlane ≃L[ℝ] TubePlane) (a w : TubePlane)
    (hQ : originalGaussParameterEquations F n (a,w) = 0)
    (hD : ‖A.symm.toContinuousLinearMap‖ *
      ‖A.toContinuousLinearMap - gaussParameterPartial n (F,(a,w))‖ < 1) :
    w ∈ originalGaussRegularRootSet F n (a 0) (a 1) := by
  apply gaussDerivative_member_regular F a w hQ
  intro u v huv
  let T := gaussParameterPartial n (F,(a,w))
  have hT : T (u - v) = 0 := by simpa only [map_sub,sub_eq_zero] using huv
  have hId : A.symm.toContinuousLinearMap ((A.toContinuousLinearMap - T) (u-v)) = u-v := by
    rw [ContinuousLinearMap.sub_apply,hT,sub_zero]
    exact A.symm_apply_apply (u-v)
  have h := (A.symm.toContinuousLinearMap.le_opNorm ((A.toContinuousLinearMap - T) (u-v))).trans
    (mul_le_mul_of_nonneg_left ((A.toContinuousLinearMap - T).le_opNorm (u-v)) (norm_nonneg _))
  rw [hId,← mul_assoc] at h
  by_contra hne
  have hpos : 0 < ‖u-v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hh := mul_lt_mul_of_pos_right hD hpos
  rw [one_mul] at hh
  exact (not_lt_of_ge h) hh

theorem originalGauss_normal_pivot_lipschitz (k n : ℕ) (hn : n + 2 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ F : CoefficientSpace k, ∀ H : ℝ, 1 ≤ H →
      coefficientEuclideanNorm F ≤ H → ∀ x y : PhysicalSpace, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      |originalNormalPhase F (n+1) x - originalNormalPhase F (n+1) y| ≤ C * H * ‖x-y‖ := by
  let X : Set PhysicalSpace := closedBall 0 1
  obtain ⟨C,hC,hJ⟩ := originalNormalPhase_uniform_jet_bound k X isBounded_closedBall
  refine ⟨C,hC,?_⟩
  intro F H hH hF x y hx hy
  have hJ' (v : PhysicalSpace) (hv : v ∈ X) :
      ‖fderiv ℝ (originalNormalPhase F (n+1)) v‖ ≤ C * H := by
    rw [originalNormal_fderiv_norm_eq_iterated]
    exact (hJ F v hv (n+1) 1 (by omega)).trans
      (mul_le_mul_of_nonneg_left hF (by linarith))
  rw [← Real.norm_eq_abs]
  exact (convex_closedBall (0 : PhysicalSpace) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun v _ => ((originalNormalPhase_contDiff F (n+1) 1).differentiable (by simp)).differentiableAt
      (x := v)) hJ'
    (by simpa only [X,mem_closedBall,dist_zero_right] using hy)
    (by simpa only [X,mem_closedBall,dist_zero_right] using hx)

theorem originalGauss_normal_pivot_persistence {k n : ℕ} (hn : n + 2 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ F : CoefficientSpace k, ∀ H K : ℝ, 1 ≤ H → 1 ≤ K →
      coefficientEuclideanNorm F ≤ H → K⁻¹ ≤ |originalNormalPhase F (n+1) 0| →
      ∀ x : PhysicalSpace, ‖x‖ ≤ 1 → ‖x‖ ≤ (4 * C * H * K)⁻¹ →
      (2 * K)⁻¹ ≤ |originalNormalPhase F (n+1) x| ∧
        0 < originalNormalPhase F (n+1) x * originalNormalPhase F (n+1) 0 := by
  obtain ⟨C,hC,hLip⟩ := originalGauss_normal_pivot_lipschitz k n hn
  refine ⟨C,hC,?_⟩
  intro F H K hH hK hF hstart x hx hsmall
  let u := originalNormalPhase F (n+1) x
  let v := originalNormalPhase F (n+1) 0
  have hK0 : 0 < K := by linarith
  have hpos : 0 < C * H := by positivity
  have hvar : |u-v| ≤ (4*K)⁻¹ := by
    have h := hLip F H hH hF x 0 hx (by simp)
    rw [sub_zero] at h
    calc
      |u-v| ≤ C * H * ‖x‖ := h
      _ ≤ C * H * (4*C*H*K)⁻¹ := mul_le_mul_of_nonneg_left hsmall hpos.le
      _ = (4*K)⁻¹ := by field_simp; ring
  have hv0 : 0 < |v| := (inv_pos.mpr hK0).trans_le hstart
  have hq : (4*K)⁻¹ < K⁻¹ := by
    apply (inv_lt_inv₀ (by positivity) hK0).2
    linarith
  have hh : |u-v| < |v| := hvar.trans_lt (hq.trans_le hstart)
  have hL : |v| ≤ |u-v| + |u| := by
    simpa only [abs_sub_comm u v,sub_add_cancel] using abs_add (v-u) u
  have hs : (2*K)⁻¹ + (4*K)⁻¹ ≤ K⁻¹ := by
    rw [mul_inv_rev,mul_inv_rev,← mul_add]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hK0.le) (by norm_num)
  refine ⟨by linarith only [hL,hvar,hstart,hs],?_⟩
  by_cases hv : 0 ≤ v
  · rw [abs_of_nonneg hv] at hv0 hh
    have hu : 0 < u := by linarith only [neg_abs_le (u-v),hh]
    exact mul_pos hu hv0
  · have hvneg : v < 0 := lt_of_not_ge hv
    rw [abs_of_neg hvneg] at hh
    have hu : u < 0 := by linarith only [le_abs_self (u-v),hh]
    exact mul_pos_of_neg_of_neg hu hvneg

end PaperI
