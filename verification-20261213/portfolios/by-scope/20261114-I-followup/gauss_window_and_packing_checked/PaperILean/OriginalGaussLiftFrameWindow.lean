import PaperILean.OriginalGaussRationalFrame
import PaperILean.OriginalGaussRegularTube

/-! Quantitative jet comparisons of the actual normal graph in the fixed
centered affine frame. These estimates require the initial pivot only. -/
noncomputable section
namespace PaperI
open Set Metric
open scoped Topology

private abbrev FirstJet := PhysicalSpace →L[ℝ] ℝ
private abbrev SecondJet := PhysicalSpace →L[ℝ] FirstJet
private abbrev ThirdJet := PhysicalSpace →L[ℝ] SecondJet

private instance : Norm ThirdJet := by
  letI : NormedAddCommGroup SecondJet := inferInstanceAs (NormedAddCommGroup SecondJet)
  letI : NormedSpace ℝ SecondJet := inferInstanceAs (NormedSpace ℝ SecondJet)
  infer_instance

private theorem gaussLiftDirection_norm (s : ℝ) (u : OriginalGaussPlane)
    (M : ℝ) (hM : 0 ≤ M) (hs : |s| ≤ M) (hu : ‖u‖ ≤ M) :
    ‖(![s,u 0,u 1] : PhysicalSpace)‖ ≤ M := by
  apply (pi_norm_le_iff_of_nonneg hM).mpr
  have h0 := (norm_le_pi_norm u (0 : Fin 2)).trans hu
  have h1 := (norm_le_pi_norm u (1 : Fin 2)).trans hu
  intro i
  fin_cases i
  · exact hs
  · exact h0
  · exact h1

private theorem gaussLiftDirection_sub_norm (s t : ℝ) (u : OriginalGaussPlane) :
    ‖(![s,u 0,u 1] : PhysicalSpace) - ![t,u 0,u 1]‖ = |s-t| := by
  have he : (![s,u 0,u 1] : PhysicalSpace) - ![t,u 0,u 1] = ![s-t,0,0] := by
    ext i
    fin_cases i <;> simp
  rw [he,originalNormal_norm_normal]

private theorem gaussJet_division_difference (u v a b M K δ : ℝ)
    (hM : 1 ≤ M) (hK : 1 ≤ K) (hδ : 0 ≤ δ)
    (ha : a ≠ 0) (hb : b ≠ 0) (ha' : |a⁻¹| ≤ K) (hb' : |b⁻¹| ≤ K)
    (hv : |v| ≤ M) (huv : |u-v| ≤ M*δ) (hab : |a-b| ≤ M*δ) :
    |u/a - v/b| ≤ 2 * M^2 * K^2 * δ := by
  have hMk : 0 ≤ M*K := by positivity
  have hInv : |a⁻¹-b⁻¹| ≤ K*K*(M*δ) := by
    rw [show a⁻¹-b⁻¹ = b⁻¹*a⁻¹*(b-a) by (field_simp; simp [mul_comm]),
      abs_mul,abs_mul,abs_sub_comm b a]
    gcongr
  rw [show u/a - v/b = (u-v)*a⁻¹+v*(a⁻¹-b⁻¹) by ring]
  calc
    _ ≤ |(u-v)*a⁻¹| + |v*(a⁻¹-b⁻¹)| := abs_add _ _
    _ ≤ (M*δ)*K + M*(K*K*(M*δ)) := by rw [abs_mul,abs_mul]; gcongr
    _ ≤ 2*M^2*K^2*δ := by
      have hprod : M*K ≤ (M*K)*(M*K) :=
        le_mul_of_one_le_right hMk (one_le_mul_of_one_le_of_one_le hM hK)
      have hh := mul_le_mul_of_nonneg_right hprod hδ
      linarith only [show (M*δ)*K ≤ M^2*K^2*δ by
        convert hh using 1 <;> ring]

private theorem gaussJet_gradient_bounds (G : PhysicalSpace → ℝ) (x y : PhysicalSpace)
    (u : OriginalGaussPlane) (M K δ : ℝ) (hM : 1 ≤ M) (hK : 1 ≤ K) (hδ : 0 ≤ δ)
    (hu : ‖u‖ ≤ 1) (hDx : ‖fderiv ℝ G x‖ ≤ M) (hDy : ‖fderiv ℝ G y‖ ≤ M)
    (hD : ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ M*δ)
    (hkx : fderiv ℝ G x ![1,0,0] ≠ 0) (hky : fderiv ℝ G y ![1,0,0] ≠ 0)
    (hix : |(fderiv ℝ G x ![1,0,0])⁻¹| ≤ K) (hiy : |(fderiv ℝ G y ![1,0,0])⁻¹| ≤ K) :
    |originalGaussNormalGradient G x u| ≤ M*K ∧
      |originalGaussNormalGradient G y u| ≤ M*K ∧
      |originalGaussNormalGradient G x u - originalGaussNormalGradient G y u| ≤
        2*M^2*K^2*δ := by
  let v : PhysicalSpace := ![0,u 0,u 1]
  let e : PhysicalSpace := ![1,0,0]
  let A : FirstJet := fderiv ℝ G x
  let B : FirstJet := fderiv ℝ G y
  have hv : ‖v‖ ≤ 1 := gaussLiftDirection_norm 0 u 1 (by norm_num) (by simp) hu
  have he : ‖e‖ = 1 := by rw [originalNormal_norm_normal,abs_one]
  have hval (T : FirstJet) (hT : ‖T‖ ≤ M) : |T v| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact (T.le_opNorm v).trans
      ((mul_le_mul hT hv (norm_nonneg _) (by positivity)).trans_eq (mul_one M))
  have hdiff (w : PhysicalSpace) (hw : ‖w‖ ≤ 1) : |A w-B w| ≤ M*δ := by
    rw [← Real.norm_eq_abs,← ContinuousLinearMap.sub_apply]
    exact ((A-B).le_opNorm w).trans
      ((mul_le_mul hD hw (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
  have hkxp : A e ≠ 0 := hkx
  have hkyp : B e ≠ 0 := hky
  change |-(A v)/(A e)| ≤ _ ∧ |-(B v)/(B e)| ≤ _ ∧
    |-(A v)/(A e) - -(B v)/(B e)| ≤ _
  refine ⟨?_,?_,?_⟩
  · rw [div_eq_mul_inv,abs_mul,abs_neg]
    gcongr
    exact hval A hDx
  · rw [div_eq_mul_inv,abs_mul,abs_neg]
    gcongr
    exact hval B hDy
  · apply gaussJet_division_difference _ _ _ _ M K δ hM hK hδ hkxp hkyp hix hiy
    · rw [abs_neg]
      exact hval B hDy
    · rw [show -(A v) - -(B v) = -(A v-B v) by ring,abs_neg]
      exact hdiff v hv
    · exact hdiff e he.le

/-- The actual first and second normal graph readouts have uniform
comparison bounds in one fixed affine frame. The bounds do not assume
Gauss admissibility along a path between the points. -/
theorem originalGauss_rational_graph_jet_variation (G : PhysicalSpace → ℝ)
    (x y : PhysicalSpace) (M K δ : ℝ) (hM : 1 ≤ M) (hK : 1 ≤ K) (hδ : 0 ≤ δ)
    (hDx : ‖fderiv ℝ G x‖ ≤ M) (hDy : ‖fderiv ℝ G y‖ ≤ M)
    (hDDx : ‖fderiv ℝ (fderiv ℝ G) x‖ ≤ M) (hDDy : ‖fderiv ℝ (fderiv ℝ G) y‖ ≤ M)
    (hD : ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ M*δ)
    (hDD : ‖fderiv ℝ (fderiv ℝ G) x - fderiv ℝ (fderiv ℝ G) y‖ ≤ M*δ)
    (hkx : fderiv ℝ G x ![1,0,0] ≠ 0) (hky : fderiv ℝ G y ![1,0,0] ≠ 0)
    (hix : |(fderiv ℝ G x ![1,0,0])⁻¹| ≤ K) (hiy : |(fderiv ℝ G y ![1,0,0])⁻¹| ≤ K)
    (u v : OriginalGaussPlane) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    |originalGaussNormalGradient G x u - originalGaussNormalGradient G y u| ≤
      2*M^2*K^2*δ ∧
    |originalGaussNormalHessian G x u v| ≤ 5*M^4*K^4 ∧
    |originalGaussNormalHessian G y u v| ≤ 5*M^4*K^4 ∧
    |originalGaussNormalHessian G x u v - originalGaussNormalHessian G y u v| ≤
      50*M^8*K^10*δ := by
  obtain ⟨hu₁,hu₂,hu₃⟩ := gaussJet_gradient_bounds G x y u M K δ hM hK hδ
    hu hDx hDy hD hkx hky hix hiy
  obtain ⟨hv₁,hv₂,hv₃⟩ := gaussJet_gradient_bounds G x y v M K δ hM hK hδ
    hv hDx hDy hD hkx hky hix hiy
  let u₁ : PhysicalSpace := ![originalGaussNormalGradient G x u,u 0,u 1]
  let u₂ : PhysicalSpace := ![originalGaussNormalGradient G y u,u 0,u 1]
  let v₁ : PhysicalSpace := ![originalGaussNormalGradient G x v,v 0,v 1]
  let v₂ : PhysicalSpace := ![originalGaussNormalGradient G y v,v 0,v 1]
  let A : SecondJet := fderiv ℝ (fderiv ℝ G) x
  let B : SecondJet := fderiv ℝ (fderiv ℝ G) y
  have hMK : 1 ≤ M*K := one_le_mul_of_one_le_of_one_le hM hK
  have hu₁' := gaussLiftDirection_norm _ u (M*K) (by positivity) hu₁ (hu.trans hMK)
  have hu₂' := gaussLiftDirection_norm _ u (M*K) (by positivity) hu₂ (hu.trans hMK)
  have hv₁' := gaussLiftDirection_norm _ v (M*K) (by positivity) hv₁ (hv.trans hMK)
  have hv₂' := gaussLiftDirection_norm _ v (M*K) (by positivity) hv₂ (hv.trans hMK)
  have hus : ‖u₁-u₂‖ ≤ 2*M^2*K^2*δ := (gaussLiftDirection_sub_norm _ _ u).trans_le hu₃
  have hvs : ‖v₁-v₂‖ ≤ 2*M^2*K^2*δ := (gaussLiftDirection_sub_norm _ _ v).trans_le hv₃
  have hop (T : SecondJet) (q w : PhysicalSpace) : |T q w| ≤ ‖T‖ * ‖q‖ * ‖w‖ := by
    rw [← Real.norm_eq_abs]
    exact ((T q).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (T.le_opNorm q) (norm_nonneg _))
  have hfirst : |A v₁ u₁| ≤ M*(M*K)*(M*K) := by
    apply (hop A v₁ u₁).trans
    gcongr
  have hsecond : |B v₂ u₂| ≤ M*(M*K)*(M*K) := by
    apply (hop B v₂ u₂).trans
    gcongr
  have hdecomp :
      A v₁ u₁ - B v₂ u₂ =
        (A-B) v₁ u₁ + B (v₁-v₂) u₁ + B v₂ (u₁-u₂) := by
    simp only [ContinuousLinearMap.sub_apply,map_sub]
    ring
  have hch₀ : |(A-B) v₁ u₁| ≤ (M*δ)*(M*K)*(M*K) := by
    apply (hop (A-B) v₁ u₁).trans
    gcongr
  have hch₁ : |B (v₁-v₂) u₁| ≤ M*(2*M^2*K^2*δ)*(M*K) := by
    apply (hop B (v₁-v₂) u₁).trans
    gcongr
  have hch₂ : |B v₂ (u₁-u₂)| ≤ M*(M*K)*(2*M^2*K^2*δ) := by
    apply (hop B v₂ (u₁-u₂)).trans
    gcongr
  have hmono : (M*δ)*(M*K)*(M*K) ≤ M^4*K^3*δ := by
    calc
      _ = M^3*K^2*δ := by ring
      _ ≤ M^4*K^3*δ := by
        apply mul_le_mul_of_nonneg_right _ hδ
        exact mul_le_mul (pow_le_pow_right₀ hM (by decide : 3 ≤ 4))
          (pow_le_pow_right₀ hK (by decide : 2 ≤ 3)) (by positivity) (by positivity)
  have hchange : |A v₁ u₁ - B v₂ u₂| ≤ (5*M^4*K^4)*δ := by
    rw [hdecomp]
    apply ((abs_add _ _).trans (add_le_add_right (abs_add _ _) _)).trans
    calc
      _ ≤ M^4*K^3*δ + M*(2*M^2*K^2*δ)*(M*K) + M*(M*K)*(2*M^2*K^2*δ) :=
        add_le_add (add_le_add (hch₀.trans hmono) hch₁) hch₂
      _ = 5*M^4*K^3*δ := by ring
      _ ≤ 5*M^4*K^4*δ := by
        gcongr <;> first | exact hK | decide
  have hscale : M*(M*K)*(M*K) ≤ 5*M^4*K^4 := by
    calc
      _ = M^3*K^2 := by ring
      _ ≤ M^4*K^4 := mul_le_mul (pow_le_pow_right₀ hM (by decide : 3 ≤ 4))
        (pow_le_pow_right₀ hK (by decide : 2 ≤ 4)) (by positivity) (by positivity)
      _ ≤ _ := by nlinarith only [show 0 ≤ M^4*K^4 by positivity]
  let a : ℝ := fderiv ℝ G x ![1,0,0]
  let b : ℝ := fderiv ℝ G y ![1,0,0]
  have hmarg : |a-b| ≤ (5*M^4*K^4)*δ := by
    rw [← Real.norm_eq_abs,show a-b =
        (fderiv ℝ G x - fderiv ℝ G y) ![1,0,0] by rfl]
    have hnorm : ‖(![1,0,0] : PhysicalSpace)‖ = 1 := by rw [originalNormal_norm_normal,abs_one]
    have h₁ : M ≤ M^4*K^4 := by
      calc
        M = M^1*K^0 := by simp
        _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hM (by decide : 1 ≤ 4))
          (pow_le_pow_right₀ hK (by decide : 0 ≤ 4)) (by positivity) (by positivity)
    have h₂ : M ≤ 5*M^4*K^4 := by
      nlinarith only [h₁,show 0 ≤ M^4*K^4 by positivity]
    calc
      _ ≤ ‖fderiv ℝ G x - fderiv ℝ G y‖ * ‖(![1,0,0] : PhysicalSpace)‖ :=
        (fderiv ℝ G x - fderiv ℝ G y).le_opNorm _
      _ ≤ M*δ := by simpa only [hnorm,mul_one] using hD
      _ ≤ _ := mul_le_mul_of_nonneg_right h₂ hδ
  have h5 : 1 ≤ 5*M^4*K^4 := by
    have hm' : 1 ≤ M^4 := one_le_pow₀ hM
    have hk' : 1 ≤ K^4 := one_le_pow₀ hK
    nlinarith only [one_le_mul_of_one_le_of_one_le hm' hk']
  have hx : |-(A v₁ u₁)/a| ≤ 5*M^4*K^4 := by
    rw [div_eq_mul_inv,abs_mul,abs_neg]
    calc
      _ ≤ (M*(M*K)*(M*K))*K := mul_le_mul hfirst hix (abs_nonneg _) (by positivity)
      _ = M^3*K^3 := by ring
      _ ≤ M^4*K^4 := mul_le_mul (pow_le_pow_right₀ hM (by decide : 3 ≤ 4))
        (pow_le_pow_right₀ hK (by decide : 3 ≤ 4)) (by positivity) (by positivity)
      _ ≤ _ := by nlinarith only [show 0 ≤ M^4*K^4 by positivity]
  have hy : |-(B v₂ u₂)/b| ≤ 5*M^4*K^4 := by
    rw [div_eq_mul_inv,abs_mul,abs_neg]
    calc
      _ ≤ (M*(M*K)*(M*K))*K := mul_le_mul hsecond hiy (abs_nonneg _) (by positivity)
      _ = M^3*K^3 := by ring
      _ ≤ M^4*K^4 := mul_le_mul (pow_le_pow_right₀ hM (by decide : 3 ≤ 4))
        (pow_le_pow_right₀ hK (by decide : 3 ≤ 4)) (by positivity) (by positivity)
      _ ≤ _ := by nlinarith only [show 0 ≤ M^4*K^4 by positivity]
  change _ ∧ |-(A v₁ u₁)/a| ≤ _ ∧ |-(B v₂ u₂)/b| ≤ _ ∧
    |-(A v₁ u₁)/a - -(B v₂ u₂)/b| ≤ _
  refine ⟨hu₃,hx,hy,?_⟩
  have h :=
    gaussJet_division_difference (-(A v₁ u₁)) (-(B v₂ u₂)) a b (5*M^4*K^4) K δ
      h5 hK hδ hkx hky hix hiy (by rw [abs_neg]; exact hsecond.trans hscale)
      (by rw [show -(A v₁ u₁) - -(B v₂ u₂) = -(A v₁ u₁-B v₂ u₂) by ring,abs_neg]; exact hchange)
      hmarg
  convert h using 1
  ring

private theorem gaussWindow_jet_bound {d : ℕ}
    (f : PhysicalSpace → ℝ) (F : CoefficientSpace d) (n : ℕ) (K : ℝ)
    (hf : f = originalNormalPhase F n) (hn : n+3 ≤ d)
    (hbound : ∀ v ∈ closedBall (0 : PhysicalSpace) 1, ∀ j : ℕ, n+j ≤ d →
      ‖iteratedFDeriv ℝ j (originalNormalPhase F n) v‖ ≤ K) :
    ∀ x ∈ closedBall (0 : PhysicalSpace) 1, ∀ y ∈ closedBall (0 : PhysicalSpace) 1,
      ‖fderiv ℝ f x‖ ≤ K ∧ ‖fderiv ℝ f y‖ ≤ K ∧
      ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ K ∧ ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ K ∧
      ‖fderiv ℝ f x-fderiv ℝ f y‖ ≤ K*‖x-y‖ ∧
      ‖fderiv ℝ (fderiv ℝ f) x-fderiv ℝ (fderiv ℝ f) y‖ ≤ K*‖x-y‖ := by
  intro x hx y hy
  have h₁ (v) (hv : v ∈ closedBall (0 : PhysicalSpace) 1) : ‖fderiv ℝ f v‖ ≤ K := by
    rw [hf, originalNormal_fderiv_norm_eq_iterated]
    exact hbound v hv 1 (by omega)
  have h₂ (v) (hv : v ∈ closedBall (0 : PhysicalSpace) 1) :
      ‖fderiv ℝ (fderiv ℝ f) v‖ ≤ K := by
    rw [hf, originalNormal_second_norm_eq_iterated]
    exact hbound v hv 2 (by omega)
  have h₃ (v) (hv : v ∈ closedBall (0 : PhysicalSpace) 1) :
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) v‖ ≤ K := by
    rw [hf, originalNormal_third_norm_eq_iterated]
    exact hbound v hv 3 (by omega)
  have H : ContDiff ℝ 3 f := hf.symm ▸ originalNormalPhase_contDiff F n 3
  have HD := H.fderiv_right (m := 2) (by norm_num)
  have HDD := HD.fderiv_right (m := 1) (by norm_num)
  refine ⟨h₁ x hx,h₁ y hy,h₂ x hx,h₂ y hy,?_,?_⟩
  · exact (convex_closedBall (0 : PhysicalSpace) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun v _ => (HD.differentiable (by norm_num)).differentiableAt (x := v)) h₂ hy hx
  · exact (convex_closedBall (0 : PhysicalSpace) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun v _ => (HDD.differentiable (by norm_num)).differentiableAt (x := v)) h₃ hy hx

/-- Quantitative variation of actual original graph jets on the unit
physical box, with the constant fixed before the normal order. -/
theorem originalGauss_actual_graph_jet_variation (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (F : CoefficientSpace k) (n : ℕ), n+3 ≤ k →
      ∀ H K : ℝ, 1 ≤ H → 1 ≤ K → coefficientEuclideanNorm F ≤ H →
      ∀ x ∈ closedBall (0 : PhysicalSpace) 1, ∀ y ∈ closedBall (0 : PhysicalSpace) 1,
      (originalNormalPhase F (n+1) x ≠ 0) →
      (originalNormalPhase F (n+1) y ≠ 0) →
      |(originalNormalPhase F (n+1) x)⁻¹| ≤ K →
      |(originalNormalPhase F (n+1) y)⁻¹| ≤ K →
      ∀ u v : OriginalGaussPlane, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      let G := originalNormalPhase F n
      |originalGaussNormalGradient G x u - originalGaussNormalGradient G y u| ≤
        2*(C*H)^2*K^2*‖x-y‖ ∧
      |originalGaussNormalHessian G x u v| ≤ 5*(C*H)^4*K^4 ∧
      |originalGaussNormalHessian G y u v| ≤ 5*(C*H)^4*K^4 ∧
      |originalGaussNormalHessian G x u v - originalGaussNormalHessian G y u v| ≤
        50*(C*H)^8*K^10*‖x-y‖ := by
  let S := closedBall (0 : PhysicalSpace) 1
  obtain ⟨C,hC,hbound⟩ := originalNormalPhase_uniform_jet_bound k S isBounded_closedBall
  refine ⟨C,hC,?_⟩
  intro F n hn H K hH hK hF x hx y hy hx₀ hy₀ hix hiy u v hu hv G
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := gaussWindow_jet_bound G F n (C*H) rfl hn
    (fun s hs j hj => (hbound F s hs n j hj).trans (mul_le_mul_of_nonneg_left hF (by positivity)))
    x hx y hy
  apply originalGauss_rational_graph_jet_variation G x y (C*H) K ‖x-y‖
    (one_le_mul_of_one_le_of_one_le hC hH) hK (norm_nonneg _) h1 h2 h3 h4 h5 h6
  · change fderiv ℝ (originalNormalPhase F n) x ![1,0,0] ≠ 0
    rwa [originalNormalPhase_dx]
  · change fderiv ℝ (originalNormalPhase F n) y ![1,0,0] ≠ 0
    rwa [originalNormalPhase_dx]
  · change |(fderiv ℝ (originalNormalPhase F n) x ![1,0,0])⁻¹| ≤ K
    rwa [originalNormalPhase_dx]
  · change |(fderiv ℝ (originalNormalPhase F n) y ![1,0,0])⁻¹| ≤ K
    rwa [originalNormalPhase_dx]
  · exact hu
  · exact hv

end PaperI
