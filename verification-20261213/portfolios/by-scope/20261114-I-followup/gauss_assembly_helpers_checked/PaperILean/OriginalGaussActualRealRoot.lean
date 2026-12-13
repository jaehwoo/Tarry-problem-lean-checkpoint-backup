import PaperILean.OriginalGaussQuantitativeRealRoot
import PaperILean.OriginalGaussParameterIFT
import Mathlib.Analysis.Normed.Group.Bounded

/-! Uniform quantitative localization for the two actual Gauss equations,
in coordinates centered by the selected original affine frame. -/
noncomputable section
namespace PaperI
open Filter Metric Set
open scoped Topology

private abbrev GaussPlane := Fin 2 → ℝ

private theorem gaussContDiff_eval {ι : Type*} [Fintype ι]
    (P : MvPolynomial ι ℝ) (r : WithTop ℕ∞) :
    ContDiff ℝ r (fun x : ι → ℝ => MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using (contDiff_const : ContDiff ℝ r (fun _ : ι → ℝ => a))
  | add P Q hP hQ => simpa using hP.add hQ
  | mul_X P j hP => simpa using hP.mul (contDiff_apply ℝ ℝ j)

private def gaussJointCoordinates {k : ℕ} (v : CoefficientSpace k × (GaussPlane × GaussPlane)) :
    OriginalGaussParameters k ⊕ Fin 2 → ℝ :=
  Sum.elim (Sum.elim v.1 ![v.2.1 0,v.2.1 1]) v.2.2

private theorem gaussJointCoordinates_contDiff (k : ℕ) (r : WithTop ℕ∞) :
    ContDiff ℝ r (@gaussJointCoordinates k) := by
  apply contDiff_pi.mpr
  intro i
  rcases i with (i|i)|i
  · exact (contDiff_apply ℝ ℝ i).comp contDiff_fst
  · fin_cases i
    · exact (contDiff_apply ℝ ℝ 0).comp (contDiff_fst.comp contDiff_snd)
    · exact (contDiff_apply ℝ ℝ 1).comp (contDiff_fst.comp contDiff_snd)
  · exact (contDiff_apply ℝ ℝ i).comp (contDiff_snd.comp contDiff_snd)

private theorem gaussJoint_coordinate_first {k : ℕ} (n : ℕ)
    (v : CoefficientSpace k × (GaussPlane × GaussPlane)) :
    originalGaussParameterEquations v.1 n v.2 0 =
      MvPolynomial.eval (gaussJointCoordinates v) (originalGaussJointFirstPolynomial k n) := by
  rw [originalGaussParameterEquations_apply]
  exact (originalGaussJointFirstPolynomial_eval v.1 n (v.2.1 0) (v.2.1 1) v.2.2).symm

private theorem gaussJoint_coordinate_second {k : ℕ} (n : ℕ)
    (v : CoefficientSpace k × (GaussPlane × GaussPlane)) :
    originalGaussParameterEquations v.1 n v.2 1 =
      MvPolynomial.eval (gaussJointCoordinates v) (originalGaussJointSecondPolynomial k n) := by
  rw [originalGaussParameterEquations_apply]
  exact (originalGauss_polynomial_pair_eval v.1 n (v.2.1 0) (v.2.1 1) v.2.2).2.symm.trans
    ((originalGaussPolynomialSlice_eval _ _ _).trans
      (originalGaussJointSecondPolynomial_eval v.1 n (v.2.1 0) (v.2.1 1) v.2.2).symm)

private theorem gaussParameterEquations_joint_contDiff (k n : ℕ) (r : WithTop ℕ∞) :
    ContDiff ℝ r (fun v : CoefficientSpace k × (GaussPlane × GaussPlane) =>
      originalGaussParameterEquations v.1 n v.2) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · have he := funext (gaussJoint_coordinate_first (k := k) n)
    have h := (gaussContDiff_eval (originalGaussJointFirstPolynomial k n) r).comp
      (gaussJointCoordinates_contDiff k r)
    exact he.symm ▸ h
  · have he := funext (gaussJoint_coordinate_second (k := k) n)
    have h := (gaussContDiff_eval (originalGaussJointSecondPolynomial k n) r).comp
      (gaussJointCoordinates_contDiff k r)
    exact he.symm ▸ h

private theorem gaussParameterEquations_smul {k : ℕ} (F : CoefficientSpace k)
    (n : ℕ) (t : ℝ) (v : GaussPlane × GaussPlane) :
    originalGaussParameterEquations (t • F) n v = t • originalGaussParameterEquations F n v := by
  have he (L : MvPolynomial (Fin 3) ℝ →ₗ[ℝ] MvPolynomial (Fin 3) ℝ) :
      MvPolynomial.eval (Sum.elim (Sum.elim (t • F) ![v.1 0,v.1 1]) v.2)
        (originalGaussJointLinearPolynomial k L) =
      t * MvPolynomial.eval (Sum.elim (Sum.elim F ![v.1 0,v.1 1]) v.2)
        (originalGaussJointLinearPolynomial k L) := by
    rw [originalGaussJointLinearPolynomial_eval,originalGaussJointLinearPolynomial_eval]
    have hs : coefficientPolynomial (t • F) = t • coefficientPolynomial F := by
      simp [coefficientPolynomial_eq_sum, Finset.smul_sum, MvPolynomial.smul_monomial, mul_left_comm]
    rw [hs,map_smul,MvPolynomial.smul_eval]
  ext i
  simp only [Pi.smul_apply,smul_eq_mul]
  fin_cases i
  · have hF := gaussJoint_coordinate_first n (F,v)
    have hTF := gaussJoint_coordinate_first n (t • F,v)
    change originalGaussParameterEquations (t • F) n v 0 =
      t * originalGaussParameterEquations F n v 0
    rw [hF,hTF]
    simp only [gaussJointCoordinates, originalGaussJointFirstPolynomial]
    exact he _
  · have hF := gaussJoint_coordinate_second n (F,v)
    have hTF := gaussJoint_coordinate_second n (t • F,v)
    change originalGaussParameterEquations (t • F) n v 1 =
      t * originalGaussParameterEquations F n v 1
    rw [hF,hTF]
    simp only [gaussJointCoordinates, originalGaussJointSecondPolynomial,
      originalGaussJointPartialPolynomial,map_add,map_mul,MvPolynomial.eval_X,Sum.elim_inl,Sum.elim_inr,
      Matrix.cons_val_zero]
    rw [he,he]
    ring

def gaussParameterPartial {k : ℕ} (n : ℕ)
    (v : CoefficientSpace k × (GaussPlane × GaussPlane)) : GaussPlane →L[ℝ] GaussPlane :=
  (fderiv ℝ (originalGaussParameterEquations v.1 n) v.2).comp
    (ContinuousLinearMap.inr ℝ GaussPlane GaussPlane)

theorem gaussParameterPartial_eq {k : ℕ} (n : ℕ) (F : CoefficientSpace k)
    (a w : GaussPlane) :
    gaussParameterPartial n (F,(a,w)) =
      fderiv ℝ (fun v => originalGaussParameterEquations F n (a,v)) w := by
  have hD := ((originalGaussParameterEquations_contDiff F n 1).differentiable (by simp)).differentiableAt
    (x := (a,w))
  have hW : HasFDerivAt (fun v : GaussPlane => (a,v))
      (ContinuousLinearMap.inr ℝ GaussPlane GaussPlane) w :=
    (hasFDerivAt_const a w).prodMk (hasFDerivAt_id w)
  exact (hD.hasFDerivAt.comp w hW).fderiv.symm

private theorem gaussParameterPartial_contDiff (k n : ℕ) :
    ContDiff ℝ 1 (@gaussParameterPartial k n) := by
  let W := gaussParameterEquations_joint_contDiff k n 2
  have hFold (v : CoefficientSpace k × (GaussPlane × GaussPlane)) :
      gaussParameterPartial n v =
        (fderiv ℝ (fun w : CoefficientSpace k × (GaussPlane × GaussPlane) =>
          originalGaussParameterEquations w.1 n w.2) v).comp
          ((ContinuousLinearMap.inr ℝ (CoefficientSpace k) (GaussPlane × GaussPlane)).comp
            (ContinuousLinearMap.inr ℝ GaussPlane GaussPlane)) := by
    obtain ⟨F,v⟩ := v
    have hC : HasFDerivAt (fun z : GaussPlane × GaussPlane => (F,z))
        (ContinuousLinearMap.inr ℝ (CoefficientSpace k) (GaussPlane × GaussPlane)) v :=
      (hasFDerivAt_const F v).prodMk (hasFDerivAt_id v)
    have hD := ((W.differentiable (by simp)).differentiableAt (x := (F,v))).hasFDerivAt.comp v hC
    change HasFDerivAt (originalGaussParameterEquations F n) _ v at hD
    change (fderiv ℝ (originalGaussParameterEquations F n) v).comp _ = _
    rw [hD.fderiv,ContinuousLinearMap.comp_assoc]
  rw [show gaussParameterPartial n = _ from funext hFold]
  exact (W.fderiv_right (m := 1) (by norm_num)).clm_comp contDiff_const

/-- The two actual equations and the actual output derivative have a common
degree-dependent Lipschitz bound in the joint unit parameter/root box.
Linearity in the complete coefficient vector retains all parent directions. -/
theorem originalGauss_actual_parameter_bounds (k n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ F : CoefficientSpace k, ∀ H : ℝ, 1 ≤ H → ‖F‖ ≤ H →
      ∀ u v : GaussPlane × GaussPlane, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      ‖originalGaussParameterEquations F n u - originalGaussParameterEquations F n v‖ ≤
        C * H * ‖u - v‖ ∧
      ‖gaussParameterPartial n (F,u) - gaussParameterPartial n (F,v)‖ ≤ C * H * ‖u - v‖ := by
  let E := GaussPlane × GaussPlane
  let K := CoefficientSpace k × E
  let Q : K → GaussPlane := fun z => originalGaussParameterEquations z.1 n z.2
  let J : K → GaussPlane →L[ℝ] GaussPlane := gaussParameterPartial n
  have hQ : ContDiff ℝ 2 Q := gaussParameterEquations_joint_contDiff k n 2
  have hJ : ContDiff ℝ 1 J := gaussParameterPartial_contDiff k n
  have hQc : Continuous (fderiv ℝ Q) := (hQ.fderiv_right (m := 1) (by norm_num)).continuous
  have hJc : Continuous (fderiv ℝ J) := (hJ.fderiv_right (m := 0) (by norm_num)).continuous
  obtain ⟨AQ,hAQ⟩ := (isCompact_closedBall (0 : K) 1).exists_bound_of_continuousOn
    (f := fderiv ℝ Q) hQc.continuousOn
  obtain ⟨AJ,hAJ⟩ := (isCompact_closedBall (0 : K) 1).exists_bound_of_continuousOn
    (f := fderiv ℝ J) hJc.continuousOn
  let C := max 1 (max AQ AJ)
  refine ⟨C,le_max_left _ _,?_⟩
  intro F H hH hFH u v hu hv
  have hH0 : 0 < H := by linarith
  let F₁ : CoefficientSpace k := H⁻¹ • F
  have hF1 : ‖F₁‖ ≤ 1 := by
    dsimp only [F₁]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hH0.le)]
    exact (inv_mul_le_iff₀ hH0).2 (by simpa using hFH)
  have hnorm (t : E) (ht : ‖t‖ ≤ 1) : (F₁,t) ∈ closedBall (0 : K) 1 := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
    exact ⟨hF1,ht⟩
  have hDq := (convex_closedBall (0 : K) 1).norm_image_sub_le_of_norm_fderiv_le (C := C)
    (fun x _ => (hQ.differentiable (by simp)).differentiableAt (x := x))
    (fun x hx => (hAQ x hx).trans ((le_max_left _ _).trans (le_max_right 1 _))) (hnorm v hv) (hnorm u hu)
  have hDj := (convex_closedBall (0 : K) 1).norm_image_sub_le_of_norm_fderiv_le (C := C)
    (fun x _ => (hJ.differentiable (by simp)).differentiableAt (x := x))
    (fun x hx => (hAJ x hx).trans ((le_max_right _ _).trans (le_max_right 1 _))) (hnorm v hv) (hnorm u hu)
  have hF : F = H • F₁ := by
    simp [F₁,smul_smul,hH0.ne']
  have heQ (w : E) : Q (F,w) = H • Q (F₁,w) := by
    change originalGaussParameterEquations F n w = H • originalGaussParameterEquations F₁ n w
    conv_lhs => rw [hF]
    exact gaussParameterEquations_smul F₁ n H w
  have heJ (w : E) : J (F,w) = H • J (F₁,w) := by
    rw [show J (F,w) = gaussParameterPartial n (F,(w.1,w.2)) by rfl,
      show J (F₁,w) = gaussParameterPartial n (F₁,(w.1,w.2)) by rfl,
      gaussParameterPartial_eq,gaussParameterPartial_eq]
    have hs : (fun z : GaussPlane => originalGaussParameterEquations F n (w.1,z)) =
        fun z => H • originalGaussParameterEquations F₁ n (w.1,z) := funext (fun z => heQ (w.1,z))
    rw [hs,fderiv_const_smul]
    exact ((originalGaussParameterEquations_contDiff F₁ n 1).differentiable (by simp)).differentiableAt.comp
      w.2 ((differentiableAt_const w.1).prodMk differentiableAt_id)
  have hd : ‖(F₁,u) - (F₁,v)‖ = ‖u-v‖ := by
    simp [Prod.norm_def, max_eq_right (norm_nonneg (u-v))]
  rw [hd] at hDq hDj
  change ‖Q (F,u)-Q (F,v)‖ ≤ _ ∧ ‖J (F,u)-J (F,v)‖ ≤ _
  constructor
  · rw [heQ u,heQ v,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hH0]
    linarith only [mul_le_mul_of_nonneg_left hDq hH0.le]
  · have hs : H • J (F₁,u) - H • J (F₁,v) = H • (J (F₁,u) - J (F₁,v)) := (smul_sub _ _ _).symm
    rw [heJ u,heJ v,hs]
    have h := norm_smul_le H (J (F₁,u) - J (F₁,v))
    rw [Real.norm_eq_abs,abs_of_pos hH0] at h
    exact h.trans (by linarith only [mul_le_mul_of_nonneg_left hDj hH0.le])

/-- Quantitative persistence of the literal equations, centered at an
already selected actual root. The continuous linear isomorphism is exactly
the output derivative at the center. -/
theorem originalGauss_actual_centered_real_root (k n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (F : CoefficientSpace k) (H B : ℝ), 1 ≤ H → 1 ≤ B → ‖F‖ ≤ H →
      ∀ A : GaussPlane ≃L[ℝ] GaussPlane, ‖A.symm.toContinuousLinearMap‖ ≤ B →
      A.toContinuousLinearMap =
        fderiv ℝ (fun v => originalGaussParameterEquations F n (0,v)) 0 →
      originalGaussParameterEquations F n (0,0) = 0 →
      let D := C * H
      let ρ := 1 / (4 * B * D)
      let η := ρ / (4 * B * D)
      ∃ b : GaussPlane → GaussPlane, b 0 = 0 ∧ ContinuousOn b (ball 0 η) ∧
        (∀ a ∈ ball (0 : GaussPlane) η,
          originalGaussParameterEquations F n (a,b a) = 0 ∧
            ‖b a‖ ≤ 2 * B * D * ‖a‖ ∧ ‖b a‖ ≤ ρ / 2) ∧
        ∀ a ∈ ball (0 : GaussPlane) η, ∀ w ∈ closedBall (0 : GaussPlane) ρ,
          originalGaussParameterEquations F n (a,w) = 0 → w = b a := by
  obtain ⟨C,hC,hbd⟩ := originalGauss_actual_parameter_bounds k n
  refine ⟨C,hC,?_⟩
  intro F H B hH hB hF A hA hDer hZero
  have hD : 1 ≤ C * H := one_le_mul_of_one_le_of_one_le hC hH
  apply originalGauss_anchored_real_root (originalGaussParameterEquations F n) A B (C * H)
    hB hD hA hZero
  · intro a w _ _
    exact ((originalGaussParameterEquations_contDiff F n 1).differentiable (by simp)).differentiableAt.comp
      w ((differentiableAt_const a).prodMk differentiableAt_id)
  · intro a w ha hw
    have hp : ‖(a,w)‖ ≤ 1 := by rw [Prod.norm_def,max_le_iff]; exact ⟨ha,hw⟩
    have h := (hbd F H hH hF (0,0) (a,w) (by simp) hp).2
    rw [gaussParameterPartial_eq, gaussParameterPartial_eq, ← hDer] at h
    have hn : ‖((0,0) : GaussPlane × GaussPlane) - (a,w)‖ = max ‖a‖ ‖w‖ := by
      simp only [Prod.mk_sub_mk, zero_sub, Prod.norm_def, norm_neg]
    rw [hn] at h
    exact h.trans (mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))) (by positivity))
  · intro a a' w ha ha' hw
    have hp : ‖(a,w)‖ ≤ 1 := by rw [Prod.norm_def,max_le_iff]; exact ⟨ha,hw⟩
    have hp' : ‖(a',w)‖ ≤ 1 := by rw [Prod.norm_def,max_le_iff]; exact ⟨ha',hw⟩
    have h := (hbd F H hH hF (a,w) (a',w) hp hp').1
    rwa [show ‖(a,w) - (a',w)‖ = ‖a-a'‖ by simp [Prod.norm_def,max_eq_left (norm_nonneg (a-a'))]] at h

end PaperI
