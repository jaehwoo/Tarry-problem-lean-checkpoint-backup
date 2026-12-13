import PaperILean.OriginalNullModelBox

/-! Rates on the full parent branch, expressed in the actual model chart. -/

noncomputable section
namespace PaperI.FullParentCore
open Set Metric

def rateV (γ : ℝ) (η : OriginalRealNullParameters → ℝ) (p : OriginalRealNullParameters) : ℝ :=
  γ+originalNullRealDt η p+η p*originalNullRealDs η p

def rateYv (γ : ℝ) (η : OriginalRealNullParameters → ℝ) (p : OriginalRealNullParameters) : ℝ :=
  originalNullRealDs (rateV γ η) p

def rateZv (γ : ℝ) (η : OriginalRealNullParameters → ℝ) (p : OriginalRealNullParameters) : ℝ :=
  originalNullRealDt (rateV γ η) p+η p*originalNullRealDs (rateV γ η) p

theorem real_dt_le_iterated (f : OriginalComplexNullParameters → ℂ)
    (p : OriginalComplexNullParameters) : ‖originalModelBoxDt f p‖ ≤ ‖iteratedFDeriv ℂ 1 f p‖ := by
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero]
  simpa [originalModelBoxDt,Prod.norm_def] using (fderiv ℂ f p).le_opNorm ((0,1) : OriginalComplexNullParameters)

theorem real_hessian_symmetry (η : OriginalRealNullParameters → ℝ) (p : OriginalRealNullParameters)
    (hη : ContDiffAt ℝ 2 η p) :
    originalNullRealDs (originalNullRealDt η) p = originalNullRealDt (originalNullRealDs η) p := by
  have hD : ContDiffAt ℝ 1 (fderiv ℝ η) p := hη.fderiv_right (m := 1) (by norm_num)
  have h₁ : HasFDerivAt (originalNullRealDt η) _ p :=
    (ContinuousLinearMap.apply ℝ ℝ ((0,1) : OriginalRealNullParameters)).hasFDerivAt.comp p
      (hD.differentiableAt (by norm_num)).hasFDerivAt
  have h₂ : HasFDerivAt (originalNullRealDs η) _ p :=
    (ContinuousLinearMap.apply ℝ ℝ ((1,0) : OriginalRealNullParameters)).hasFDerivAt.comp p
      (hD.differentiableAt (by norm_num)).hasFDerivAt
  change fderiv ℝ (originalNullRealDt η) p (1,0) = fderiv ℝ (originalNullRealDs η) p (0,1)
  rw [h₁.fderiv,h₂.fderiv]
  exact (hη.isSymmSndFDerivAt (by norm_num)).eq (1,0) (0,1)

theorem rate_derivatives (γ : ℝ) (η : OriginalRealNullParameters → ℝ)
    (p : OriginalRealNullParameters) (hη : ContDiffAt ℝ 2 η p) :
    DifferentiableAt ℝ (rateV γ η) p ∧
    rateYv γ η p = originalNullRealDt (originalNullRealDs η) p + (originalNullRealDs η p)^2 +
      η p*originalNullRealDs (originalNullRealDs η) p ∧
    rateZv γ η p = originalNullRealDt (originalNullRealDt η) p +
      2*η p*originalNullRealDt (originalNullRealDs η) p + originalNullRealDt η p*originalNullRealDs η p +
      η p*(originalNullRealDs η p)^2+(η p)^2*originalNullRealDs (originalNullRealDs η) p := by
  have hD : ContDiffAt ℝ 1 (fderiv ℝ η) p := hη.fderiv_right (m := 1) (by norm_num)
  have hDs : DifferentiableAt ℝ (originalNullRealDs η) p :=
    (hD.clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hDt : DifferentiableAt ℝ (originalNullRealDt η) p :=
    (hD.clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hV : HasFDerivAt (rateV γ η) _ p :=
    (hDt.hasFDerivAt.const_add γ).add ((hη.differentiableAt (by norm_num)).hasFDerivAt.mul hDs.hasFDerivAt)
  refine ⟨hV.differentiableAt,?_,?_⟩
  · unfold rateYv
    rw [originalNullRealDs,hV.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    change originalNullRealDs (originalNullRealDt η) p +
      (η p*originalNullRealDs (originalNullRealDs η) p+originalNullRealDs η p*originalNullRealDs η p) = _
    rw [real_hessian_symmetry η p hη]
    ring
  · unfold rateZv
    rw [originalNullRealDt, originalNullRealDs, hV.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    change originalNullRealDt (originalNullRealDt η) p +
        (η p*originalNullRealDt (originalNullRealDs η) p+originalNullRealDs η p*originalNullRealDt η p) +
      η p*(originalNullRealDs (originalNullRealDt η) p+
        (η p*originalNullRealDs (originalNullRealDs η) p+originalNullRealDs η p*originalNullRealDs η p)) = _
    rw [real_hessian_symmetry η p hη]
    ring

theorem bounded_rates (γ ε : ℝ) (η : OriginalRealNullParameters → ℝ)
    (p : OriginalRealNullParameters) (hη : ContDiffAt ℝ 2 η p) (hε1 : ε ≤ 1)
    (h₀ : |η p| ≤ ε)
    (hs : |originalNullRealDs η p| ≤ ε) (ht : |originalNullRealDt η p| ≤ ε)
    (hss : |originalNullRealDs (originalNullRealDs η) p| ≤ ε)
    (hst : |originalNullRealDt (originalNullRealDs η) p| ≤ ε)
    (htt : |originalNullRealDt (originalNullRealDt η) p| ≤ ε) :
    |originalNullRealDs η p|+|rateYv γ η p|+|rateZv γ η p| ≤ 10*ε ∧
      |rateV γ η p| ≤ |γ|+2*ε := by
  obtain ⟨_,hY,hZ⟩ := rate_derivatives γ η p hη
  have hmul {x y : ℝ} (hx : |x| ≤ ε) (hy : |y| ≤ ε) : |x*y| ≤ ε := by
    rw [abs_mul]
    exact (mul_le_mul (hx.trans hε1) hy (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hsq {x : ℝ} (hx : |x| ≤ ε) : |x^2| ≤ ε := by rw [pow_two]; exact hmul hx hx
  have hY' : |rateYv γ η p| ≤ 3*ε := by
    rw [hY]
    have h1 := (abs_add _ _).trans (add_le_add hst (hsq hs))
    have h2 := (abs_add _ _).trans (add_le_add h1 (hmul h₀ hss))
    linarith only [h2]
  have hZ' : |rateZv γ η p| ≤ 6*ε := by
    rw [hZ]
    have h1 : |2*η p*originalNullRealDt (originalNullRealDs η) p| ≤ 2*ε := by
      rw [mul_assoc,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      exact mul_le_mul_of_nonneg_left (hmul h₀ hst) (by norm_num)
    have h2 := (abs_add _ _).trans (add_le_add htt h1)
    have h3 := (abs_add _ _).trans (add_le_add h2 (hmul ht hs))
    have h4 := (abs_add _ _).trans (add_le_add h3 (hmul h₀ (hsq hs)))
    have h5 := (abs_add _ _).trans (add_le_add h4 (hmul (hsq h₀) hss))
    linarith only [h5]
  refine ⟨by linarith only [hs,hY',hZ'],?_⟩
  unfold rateV
  have h1 := (abs_add _ _).trans (add_le_add (le_refl |γ|) ht)
  have h2 := (abs_add _ _).trans (add_le_add h1 (hmul h₀ hs))
  linarith only [h2]

theorem real_rate_from_holomorphic (f : OriginalComplexNullParameters → ℂ)
    (γ R ε : ℝ) (hf : AnalyticOnNhd ℂ f (ball 0 R))
    (p : OriginalRealNullParameters) (hp : p ∈ ball 0 R) (hε1 : ε ≤ 1)
    (hjet : ∀ j ≤ 2, ‖iteratedFDeriv ℂ j f (originalNullRealEmbedding p)‖ ≤ ε) :
    let η := originalNullRealRestriction f
    |originalNullRealDs η p|+|rateYv γ η p|+|rateZv γ η p| ≤ 10*ε ∧
      |rateV γ η p| ≤ |γ|+2*ε := by
  dsimp only
  have hp' : originalNullRealEmbedding p ∈ ball (0 : OriginalComplexNullParameters) R := by
    simpa only [Metric.mem_ball,dist_zero_right,originalNullRealEmbedding_norm] using hp
  have ha := (hf _ hp').differentiableAt
  have hb := (hf.fderiv _ hp').differentiableAt
  have h₀ : |originalNullRealRestriction f p| ≤ ε :=
    (Complex.abs_re_le_norm _).trans (by simpa only [norm_iteratedFDeriv_zero] using hjet 0 (by decide))
  have hs : |originalNullRealDs (originalNullRealRestriction f) p| ≤ ε := by
    rw [originalNullRealDs_restrict f ha]
    exact (Complex.abs_re_le_norm _).trans ((originalModelBoxDs_bound f _).trans (hjet 1 (by decide)))
  have ht : |originalNullRealDt (originalNullRealRestriction f) p| ≤ ε := by
    rw [originalNullRealDt_restrict f ha]
    exact (Complex.abs_re_le_norm _).trans ((real_dt_le_iterated f _).trans (hjet 1 (by decide)))
  obtain ⟨hss,hst,htt⟩ := originalNullRealDD_restrict f R hf p hp
  apply bounded_rates γ ε _ p (originalNullRestriction_analytic_contDiffAt f R hf hp) hε1 h₀ hs ht
  · rw [hss]
    apply (Complex.abs_re_le_norm _).trans
    exact (originalModelBoxDD_bound f _ (1,0) (1,0) (by simp [Prod.norm_def]) (by simp [Prod.norm_def]) hb).trans (hjet 2 le_rfl)
  · rw [hst]
    apply (Complex.abs_re_le_norm _).trans
    exact (originalModelBoxDD_bound f _ (1,0) (0,1) (by simp [Prod.norm_def]) (by simp [Prod.norm_def]) hb).trans (hjet 2 le_rfl)
  · rw [htt]
    apply (Complex.abs_re_le_norm _).trans
    exact (originalModelBoxDD_bound f _ (0,1) (0,1) (by simp [Prod.norm_def]) (by simp [Prod.norm_def]) hb).trans (hjet 2 le_rfl)

def actualSlope (γ : ℝ) (η : OriginalRealNullParameters → ℝ) (q : OriginalRealNullParameters) : ℝ :=
  γ*q.2+η (originalNullCartesianParameters γ q)

def actualZ (d f : OriginalRealNullParameters → ℝ) (q : OriginalRealNullParameters) : ℝ :=
  fderiv ℝ f q (d q,1)

theorem actualSlope_in_model (γ : ℝ) (η : OriginalRealNullParameters → ℝ)
    (q : OriginalRealNullParameters) (hη : DifferentiableAt ℝ η (originalNullCartesianParameters γ q)) :
    originalNullRealDs (actualSlope γ η) q = originalNullRealDs η (originalNullCartesianParameters γ q) ∧
    actualZ (actualSlope γ η) (actualSlope γ η) q = rateV γ η (originalNullCartesianParameters γ q) := by
  have hγ := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := q)).const_mul γ
  have hη' := (hη.hasFDerivAt.comp q (originalNullCartesian_hasFDerivAt γ q))
  have hmain : HasFDerivAt (actualSlope γ η) _ q := hγ.add hη'
  constructor
  · rw [originalNullRealDs,hmain.fderiv]
    simp [originalNullCartesianDerivative,originalNullRealDs]
  · unfold actualZ
    rw [hmain.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smul_apply,smul_eq_mul, originalNullCartesianDerivative,
      ContinuousLinearMap.prod_apply,ContinuousLinearMap.sub_apply]
    change γ*1+fderiv ℝ η (originalNullCartesianParameters γ q)
      (actualSlope γ η q - γ*q.2*1,1) = _
    simp only [mul_one]
    rw [show actualSlope γ η q-γ*q.2=η (originalNullCartesianParameters γ q) by
      unfold actualSlope; ring]
    have hvec : (η (originalNullCartesianParameters γ q), (1:ℝ)) = (0,1) +
        η (originalNullCartesianParameters γ q) • (1,0) := by ext <;> simp
    rw [hvec,map_add,ContinuousLinearMap.map_smul]
    simp only [rateV,originalNullRealDt,originalNullRealDs,smul_eq_mul]
    ring

theorem actualRates_in_model (γ : ℝ) (η : OriginalRealNullParameters → ℝ)
    (q : OriginalRealNullParameters) (hη : ContDiffAt ℝ 2 η (originalNullCartesianParameters γ q)) :
    let d := actualSlope γ η
    let v := actualZ d d
    let p := originalNullCartesianParameters γ q
    originalNullRealDs d q = originalNullRealDs η p ∧ v q = rateV γ η p ∧
    originalNullRealDs v q = rateYv γ η p ∧ actualZ d v q = rateZv γ η p := by
  dsimp only
  let p := originalNullCartesianParameters γ q
  let d := actualSlope γ η
  have hnear := (originalNullCartesian_hasFDerivAt γ q).continuousAt.eventually
    (hη.eventually (by simp : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞)))
  have he : actualZ d d =ᶠ[nhds q] (fun w => rateV γ η (originalNullCartesianParameters γ w)) := by
    filter_upwards [hnear] with w hw
    exact (actualSlope_in_model γ η w (hw.differentiableAt (by norm_num))).2
  have hR := (rate_derivatives γ η p hη).1
  obtain ⟨hd,hv⟩ := actualSlope_in_model γ η q (hη.differentiableAt (by norm_num))
  refine ⟨hd,hv,?_,?_⟩
  · rw [originalNullRealDs,he.fderiv_eq,originalNullCartesian_realDerivative γ _ q hR]
    simp [rateYv,originalNullRealDs]
  · unfold actualZ
    change fderiv ℝ (actualZ d d) q (d q,1) = _
    rw [he.fderiv_eq,originalNullCartesian_realDerivative γ _ q hR]
    change fderiv ℝ (rateV γ η) p (d q-γ*q.2*1,1) = _
    simp only [mul_one]
    rw [show d q-γ*q.2=η p by dsimp [d,actualSlope,p]; ring]
    have hvec : (η p, (1:ℝ)) = (0,1) + η p • (1,0) := by ext <;> simp
    rw [hvec,map_add,ContinuousLinearMap.map_smul]
    rfl

def modelBoxRateFactor (k n : ℕ) (Ca H M : ℝ) : ℝ :=
  Ca*(H*(1+H)*(Ca*(2*H*originalModelBoxNormalBound k n H M)))

theorem original_model_box_rate_bounds {k : ℕ} {F F₀ : CoefficientSpace k} {n N : ℕ}
    {r B γ H M δ Ca Cp τ : ℝ} {q : PhysicalSpace} {Bphys : PositiveFrame}
    {e : Fin 3 → ℝ} {a : ℝ} {b d : OriginalComplexNullParameters → ℂ}
    (h : OriginalModelBoxResult F F₀ n N r B γ H M δ Ca Cp τ q Bphys e a b d)
    (hγ : |γ| ≤ H) (hδ : modelBoxRateFactor k n Ca H M*δ ≤ 1) :
    let η := originalNullRealRestriction d
    let slope := actualSlope γ η
    let v := actualZ slope slope
    ∀ p : OriginalRealNullParameters, originalNullCartesianParameters γ p ∈ ball 0 (20*M) →
      |η (originalNullCartesianParameters γ p)| ≤ 1 ∧
      |originalNullRealDs slope p|+|originalNullRealDs v p|+|actualZ slope v p| ≤
        10*(modelBoxRateFactor k n Ca H M*δ) ∧ |v p| ≤ H+2 := by
  dsimp only
  intro p hp
  let x := originalNullCartesianParameters γ p
  let E := modelBoxRateFactor k n Ca H M*δ
  have hp' : originalNullRealEmbedding x ∈ closedBall (0 : OriginalComplexNullParameters) (20*M) := by
    simp only [mem_closedBall,dist_zero_right,originalNullRealEmbedding_norm]
    exact (by simpa only [mem_ball,dist_zero_right,x] using hp : ‖x‖ < 20*M).le
  have hn (j : ℕ) (hj : j ≤ 2) : ‖iteratedFDeriv ℂ j d (originalNullRealEmbedding x)‖ ≤ E :=
    (h.normal_slope_deviation _ hp' j (hj.trans (le_max_right N 2))).2
  have hd : AnalyticOnNhd ℂ d (ball 0 (20*M)) := by
    have hγt : AnalyticOnNhd ℂ (fun p : OriginalComplexNullParameters => (γ : ℂ)*p.2) (ball 0 (20*M)) :=
      analyticOnNhd_const.mul analyticOnNhd_snd
    convert h.analytic_slope.sub hγt using 1
    funext t
    simp only [Pi.sub_apply,originalModelBoxComplexD]
    ring
  have hD := originalNullRestriction_analytic_contDiffAt d (20*M) hd hp
  obtain ⟨hs,hv,hY,hZ⟩ := actualRates_in_model γ (originalNullRealRestriction d) p hD
  have hRate := real_rate_from_holomorphic d γ (20*M) E hd x hp hδ hn
  have hSmall : |originalNullRealRestriction d x| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans ((by simpa only [norm_iteratedFDeriv_zero] using hn 0 (by decide) :
      ‖d (originalNullRealEmbedding x)‖ ≤ E).trans hδ)
  refine ⟨hSmall,?_ ,?_⟩
  · rw [hs,hY,hZ]
    exact hRate.1
  · rw [hv]
    change |rateV γ (originalNullRealRestriction d) x| ≤ H+2
    apply hRate.2.trans
    have hE : E ≤ 1 := hδ
    linarith only [hγ,hE]

end PaperI.FullParentCore
