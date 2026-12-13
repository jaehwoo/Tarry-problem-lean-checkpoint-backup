import PaperILean.OriginalModelBoxComplexPolynomial
import PaperILean.PublishedModelBoxAnalyticInputs

/-! The selected normal root on a full complex model box. The explicit
normal disc and perturbation bounds derive from the original coefficients. -/

noncomputable section
namespace PaperI
open Set Metric

def originalModelBoxNormalEquation {k : ℕ} (F : CoefficientSpace k) (n : ℕ)
    (r B γ : ℝ) (w : OriginalComplexNullParameters × ℂ) : ℂ :=
  originalComplexNormal F n (originalNullModelFiber (r : ℂ) (B : ℂ) (γ : ℂ) w.1 w.2)

theorem originalNullModelCenter_analytic (r B γ : ℂ) {S : Set OriginalComplexNullParameters} :
    AnalyticOnNhd ℂ (fun p : OriginalComplexNullParameters => originalNullModelCenter r B γ p.1 p.2) S := by
  unfold originalNullModelCenter
  apply AnalyticOnNhd.add
  · apply AnalyticOnNhd.add
    · simpa only [div_eq_mul_inv] using
        (analyticOnNhd_const.mul (analyticOnNhd_fst.pow 2)).mul
          (analyticOnNhd_const (v := (2 : ℂ)⁻¹))
    · exact (analyticOnNhd_const.mul analyticOnNhd_fst).mul analyticOnNhd_snd
  · simpa only [div_eq_mul_inv] using
      (analyticOnNhd_const.mul (analyticOnNhd_snd.pow 3)).mul
        (analyticOnNhd_const (v := (6 : ℂ)⁻¹))

theorem originalModelBoxNormalEquation_analytic {k : ℕ} (F : CoefficientSpace k)
    (n : ℕ) (r B γ : ℝ) (S : Set (OriginalComplexNullParameters × ℂ)) :
    AnalyticOnNhd ℂ (originalModelBoxNormalEquation F n r B γ) S := by
  apply originalComplexNormal_analytic
  have hs : AnalyticOnNhd ℂ (fun p : OriginalComplexNullParameters × ℂ => p.1.1) S :=
    (analyticOnNhd_fst (t := Set.univ)).comp analyticOnNhd_fst (mapsTo_univ _ _)
  have ht : AnalyticOnNhd ℂ (fun p : OriginalComplexNullParameters × ℂ => p.1.2) S :=
    (analyticOnNhd_snd (t := Set.univ)).comp analyticOnNhd_fst (mapsTo_univ _ _)
  intro i
  fin_cases i
  · exact analyticOnNhd_snd.add ((originalNullModelCenter_analytic (S := Set.univ) r B γ).comp
      analyticOnNhd_fst (mapsTo_univ _ _))
  · simpa only [div_eq_mul_inv] using hs.add ((analyticOnNhd_const.mul (ht.pow 2)).mul
      (analyticOnNhd_const (v := (2 : ℂ)⁻¹)))
  · exact ht

theorem originalComplexNormal_fiber_deriv {k : ℕ} (F : CoefficientSpace k)
    (n : ℕ) (cy cz ct w : ℂ) :
    HasDerivAt (fun u => originalComplexNormal F n ![u+cy,cz,ct])
      (originalComplexNormal F (n+1) ![w+cy,cz,ct]) w := by
  simp only [originalComplexNormal, originalNormalPolynomial_succ]
  generalize originalNormalPolynomial F n = poly
  induction poly using MvPolynomial.induction_on with
  | C a => simpa [MvPolynomial.pderiv_C] using hasDerivAt_const w (a : ℂ)
  | add a b ha hb => simpa [MvPolynomial.eval₂_add] using ha.add hb
  | mul_X poly i ih =>
    have hcoord : HasDerivAt (fun u : ℂ => (![u+cy,cz,ct] : Fin 3 → ℂ) i)
        ((![1,0,0] : Fin 3 → ℂ) i) w := by
      fin_cases i
      · exact (hasDerivAt_id w).add_const cy
      · exact hasDerivAt_const w cz
      · exact hasDerivAt_const w ct
    have hm := ih.mul hcoord
    convert hm using 1
    · funext u
      simp [MvPolynomial.eval₂_mul]
    · rw [MvPolynomial.pderiv_mul, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul,
        MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
        show MvPolynomial.eval₂ Complex.ofRealHom ![w+cy,cz,ct] (MvPolynomial.pderiv 0 (MvPolynomial.X i)) =
          (![1,0,0] : Fin 3 → ℂ) i by fin_cases i <;> simp [MvPolynomial.pderiv_X]]

def originalModelBoxSize (H R : ℝ) : ℝ := 10*H^2*(1+R)^3

theorem originalModelBox_fiber_bound (r B γ : ℝ) (H R : ℝ) (hH : 1 ≤ H) (hR : 0 ≤ R)
    (hr : |r| ≤ H) (hB : |B| ≤ H) (hγ : |γ| ≤ H)
    (p : OriginalComplexNullParameters) (hp : ‖p‖ ≤ R) (w : ℂ) (hw : ‖w‖ ≤ 1)
    (i : Fin 3) : ‖originalNullModelFiber (r : ℂ) (B : ℂ) (γ : ℂ) p w i‖ ≤ originalModelBoxSize H R := by
  have hs : ‖p.1‖ ≤ R := (le_max_left _ _).trans hp
  have ht : ‖p.2‖ ≤ R := (le_max_right _ _).trans hp
  have hr' : ‖(r : ℂ)‖ ≤ H := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hr
  have hB' : ‖(B : ℂ)‖ ≤ H := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hB
  have hγ' : ‖(γ : ℂ)‖ ≤ H := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hγ
  have hH0 : 0 ≤ H := by linarith
  have h1 : H*R^2/2 ≤ H^2*(1+R)^3 := by
    calc
      _ ≤ H^2*R^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hH) (sq_nonneg R), sq_nonneg R]
      _ ≤ _ := by gcongr; nlinarith [mul_nonneg hR (sq_nonneg R)]
  have h2 : H*R*R ≤ H^2*(1+R)^3 := by
    calc
      _ = H*R^2 := by ring
      _ ≤ H^2*R^2 := by gcongr; nlinarith [mul_nonneg hH0 (sub_nonneg.mpr hH)]
      _ ≤ _ := by gcongr; nlinarith [mul_nonneg hR (sq_nonneg R)]
  have h3 : H*H*R^3/6 ≤ H^2*(1+R)^3 := by
    calc
      _ ≤ H^2*R^3 := by rw [← pow_two]; exact div_le_self (by positivity) (by norm_num)
      _ ≤ _ := by gcongr; linarith
  have h4 : 1 ≤ H^2*(1+R)^3 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hH) (one_le_pow₀ (by linarith))
  have h5 : R ≤ H^2*(1+R)^3 := by
    calc
      R ≤ (1+R)^3 := by nlinarith [mul_nonneg hR (sq_nonneg R)]
      _ ≤ H^2*(1+R)^3 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hH)
  have hn2 : ‖(2:ℂ)‖ = 2 := by norm_num
  have hn6 : ‖(6:ℂ)‖ = 6 := by norm_num
  fin_cases i
  · simp only [originalNullModelFiber, originalNullModelCenter, Matrix.cons_val_zero]
    apply (norm_add_le _ _).trans
    have hb : ‖(r : ℂ)*p.1^2/2 + (B : ℂ)*p.1*p.2 + (B : ℂ)*(γ : ℂ)*p.2^3/6‖ ≤
        H*R^2/2 + H*R*R + H*H*R^3/6 := by
      apply (norm_add_le _ _).trans
      apply add_le_add
      · apply (norm_add_le _ _).trans
        simp only [norm_mul, norm_div, norm_pow, hn2]
        apply add_le_add <;> gcongr
      · simp only [norm_mul, norm_div, norm_pow, hn6]
        gcongr
    unfold originalModelBoxSize
    linarith
  · simp only [originalNullModelFiber, originalNullModelParameters, Matrix.cons_val_one]
    apply (norm_add_le _ _).trans
    have hb : ‖(γ : ℂ)*p.2^2/2‖ ≤ H*R^2/2 := by
      simp only [norm_div, norm_mul, norm_pow, hn2]
      gcongr
    unfold originalModelBoxSize
    linarith
  · change ‖p.2‖ ≤ 10*H^2*(1+R)^3
    linarith

def originalModelBoxPolynomialBound (k n : ℕ) (H R : ℝ) : ℝ :=
  (1+Fintype.card (MonomialIndex k)) * ((k : ℝ)+1)^n * (originalModelBoxSize H R)^k

theorem originalModelBoxPolynomialBound_one_le (k n : ℕ) (H R : ℝ) (hH : 1 ≤ H) (hR : 0 ≤ R) :
    1 ≤ originalModelBoxPolynomialBound k n H R := by
  unfold originalModelBoxPolynomialBound originalModelBoxSize
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hc : 0 ≤ (Fintype.card (MonomialIndex k) : ℝ) := Nat.cast_nonneg _
  have hQ : 1 ≤ 10 * H^2 * (1+R)^3 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hH))
      (one_le_pow₀ (by linarith))
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith)
    (one_le_pow₀ (by linarith))) (one_le_pow₀ hQ)

theorem originalModelBoxNormalEquation_bound {k : ℕ} (F : CoefficientSpace k) (n : ℕ)
    (r B γ : ℝ) (H R : ℝ) (hH : 1 ≤ H) (hR : 0 ≤ R)
    (hr : |r| ≤ H) (hB : |B| ≤ H) (hγ : |γ| ≤ H)
    (p : OriginalComplexNullParameters) (hp : ‖p‖ ≤ R) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖originalModelBoxNormalEquation F n r B γ (p,w)‖ ≤
      originalModelBoxPolynomialBound k n H R * coefficientEuclideanNorm F := by
  apply (originalComplexNormal_norm_bound F n (originalModelBoxSize H R) ?_ _
    (originalModelBox_fiber_bound r B γ H R hH hR hr hB hγ p hp w hw)).trans
  · unfold originalModelBoxPolynomialBound
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith : (Fintype.card (MonomialIndex k) : ℝ) ≤ 1 + Fintype.card (MonomialIndex k))
      (by positivity)) (by unfold originalModelBoxSize; positivity))
      (coefficientEuclideanNorm_nonneg _)
  · unfold originalModelBoxSize
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ hH)) (one_le_pow₀ (by linarith))

theorem originalModelBoxNormalEquation_deriv {k : ℕ} (F : CoefficientSpace k) (n : ℕ)
    (r B γ : ℝ) (p : OriginalComplexNullParameters) (w : ℂ) :
    HasDerivAt (fun u => originalModelBoxNormalEquation F n r B γ (p,u))
      (originalModelBoxNormalEquation F (n+1) r B γ (p,w)) w :=
  originalComplexNormal_fiber_deriv F n (originalNullModelCenter (r : ℂ) (B : ℂ) (γ : ℂ) p.1 p.2)
    (originalNullModelParameters (γ : ℂ) p).1 p.2 w

theorem originalModelBoxNormalEquation_sub {k : ℕ} (F G : CoefficientSpace k) (n : ℕ)
    (r B γ : ℝ) (p : OriginalComplexNullParameters) (w : ℂ) :
    originalModelBoxNormalEquation (F-G) n r B γ (p,w) =
      originalModelBoxNormalEquation F n r B γ (p,w)-originalModelBoxNormalEquation G n r B γ (p,w) :=
  originalComplexNormal_sub F G n _

def originalModelBoxNormalRadius (H L : ℝ) : ℝ := 1/(8*H^2*L)

theorem originalModelBox_normal_root (hIFT : PublishedQuantitativeHolomorphicImplicitFunction)
    {k : ℕ} (F F₀ : CoefficientSpace k) (f : ℝ → ℝ) (n : ℕ) (hn : 1 ≤ n)
    (r B γ lam mu K H R L δ : ℝ) (hH : 1 ≤ H) (hR : 0 < R) (hL : 1 ≤ L)
    (hrγ : r*γ = 0) (hr : |r| ≤ H) (hB : |B| ≤ H) (hγ : |γ| ≤ H)
    (hF₀ : ∀ x, phase F₀ x = f (originalNullModelInvariant r B γ x) +
      lam*originalNullModelTangential γ x + mu*x 2 + K)
    (hcoeff₀ : coefficientEuclideanNorm F₀ ≤ H)
    (hbase : originalNormalPhase F₀ n 0 = 0)
    (hbase' : 1/H ≤ |originalNormalPhase F₀ (n+1) 0|)
    (hLn : originalModelBoxPolynomialBound k n H R ≤ L)
    (hLn₁ : originalModelBoxPolynomialBound k (n+1) H R ≤ L)
    (hLn₂ : originalModelBoxPolynomialBound k (n+2) H R ≤ L)
    (hδ : coefficientEuclideanNorm (F-F₀) ≤ δ)
    (hsmall : L*δ ≤ originalModelBoxNormalRadius H L / (4*H)) :
    ∃ b : OriginalComplexNullParameters → ℂ, AnalyticOnNhd ℂ b (ball 0 R) ∧
      ∀ p ∈ ball (0 : OriginalComplexNullParameters) R,
        ‖b p‖ ≤ 2*H*L*δ ∧ ‖b p‖ < originalModelBoxNormalRadius H L ∧
        originalModelBoxNormalEquation F n r B γ (p,b p) = 0 ∧
        1/(2*H) ≤ ‖originalModelBoxNormalEquation F (n+1) r B γ (p,b p)‖ ∧
        (∀ w : ℂ, ‖w‖ ≤ originalModelBoxNormalRadius H L →
          originalModelBoxNormalEquation F n r B γ (p,w) = 0 → w = b p) := by
  let ρ := originalModelBoxNormalRadius H L
  let a : ℂ := (originalNormalPhase F₀ (n+1) 0 : ℂ)
  have hH' : 0 < H := by linarith
  have hL' : 0 < L := by linarith
  have hδ' : 0 ≤ δ := (coefficientEuclideanNorm_nonneg _).trans hδ
  have hρ : 0 < ρ := by dsimp [ρ, originalModelBoxNormalRadius]; positivity
  have hρ1 : ρ ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 8*H^2*L)).mpr
    rw [one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hL (sq_nonneg H), sq_nonneg (H-1)]
  have ha : 1/H ≤ ‖a‖ := by simpa only [a, Complex.norm_real, Real.norm_eq_abs] using hbase'
  have ha0 : 0 < ‖a‖ := (by positivity : 0 < 1/H).trans_le ha
  have hane : a ≠ 0 := norm_pos_iff.mp ha0
  have haxis (j : ℕ) (hj : 1 ≤ j) (p : OriginalComplexNullParameters) (w : ℂ) :
      originalModelBoxNormalEquation F₀ j r B γ (p,w) = originalComplexNormal F₀ j ![w,0,0] :=
    originalComplexNormal_exact_model F₀ f r B γ lam mu K hrγ hF₀ j hj p w
  have haxis_zero (j : ℕ) : originalComplexNormal F₀ j ![0,0,0] = (originalNormalPhase F₀ j 0 : ℂ) := by
    have hz : (![0,0,0] : Fin 3 → ℂ) = (fun i : Fin 3 => (((0 : PhysicalSpace) i : ℝ) : ℂ)) := by
      funext i
      fin_cases i <;> simp
    rw [hz, originalComplexNormal_real]
  have hbnd (j : ℕ) (hj : originalModelBoxPolynomialBound k j H R ≤ L)
      (p : OriginalComplexNullParameters) (hp : ‖p‖ ≤ R) (w : ℂ) (hw : ‖w‖ ≤ 1) :
      ‖originalModelBoxNormalEquation F j r B γ (p,w)-originalModelBoxNormalEquation F₀ j r B γ (p,w)‖ ≤ L*δ := by
    rw [← originalModelBoxNormalEquation_sub]
    exact (originalModelBoxNormalEquation_bound (F-F₀) j r B γ H R hH hR.le hr hB hγ p hp w hw).trans
      (mul_le_mul hj hδ (coefficientEuclideanNorm_nonneg _) hL'.le)
  have hmodelVar (w : ℂ) (hw : ‖w‖ ≤ ρ) :
      ‖originalModelBoxNormalEquation F₀ (n+1) r B γ (0,w) - a‖ ≤ L*H*ρ := by
    have hzero : originalModelBoxNormalEquation F₀ (n+1) r B γ (0,0) = a := by
      rw [haxis _ (by omega), haxis_zero]
    rw [← hzero]
    have hsl := (convex_closedBall (0 : ℂ) ρ).norm_image_sub_le_of_norm_deriv_le
      (f := fun w => originalModelBoxNormalEquation F₀ (n+1) r B γ (0,w)) (C := L*H)
      (fun w _ => (originalModelBoxNormalEquation_deriv F₀ (n+1) r B γ 0 w).differentiableAt)
      (by
        intro w hw
        rw [(originalModelBoxNormalEquation_deriv F₀ (n+1) r B γ 0 w).deriv]
        have hw' : ‖w‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
        simpa only [Nat.add_assoc] using
          (originalModelBoxNormalEquation_bound F₀ (n+2) r B γ H R hH hR.le hr hB hγ 0
            (by simpa using hR.le) w (hw'.trans hρ1)).trans
            (mul_le_mul hLn₂ hcoeff₀ (coefficientEuclideanNorm_nonneg _) hL'.le))
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ.le : (0:ℂ) ∈ closedBall 0 ρ)
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hw : w ∈ closedBall 0 ρ)
    exact (by simpa using hsl : _ ≤ L*H*‖w‖).trans
      (mul_le_mul_of_nonneg_left hw (mul_nonneg hL'.le hH'.le))
  have hderiv (p : OriginalComplexNullParameters) (hp : ‖p‖ ≤ R) (w : ℂ) (hw : ‖w‖ ≤ ρ) :
      ‖originalModelBoxNormalEquation F (n+1) r B γ (p,w)-a‖ ≤ ‖a‖/2 := by
    have hV : ‖originalModelBoxNormalEquation F₀ (n+1) r B γ (p,w) - a‖ ≤ L*H*ρ := by
      rw [haxis _ (by omega), ← haxis (n+1) (by omega) 0 w]
      exact hmodelVar w hw
    have hb := hbnd (n+1) hLn₁ p hp w (hw.trans hρ1)
    have hρcalc : L*H*ρ = 1/(8*H) := by dsimp [ρ, originalModelBoxNormalRadius]; field_simp; ring
    have hsmall' : L*δ ≤ 1/(4*H) := hsmall.trans (div_le_div_of_nonneg_right hρ1 (by positivity))
    have hs : L*δ + L*H*ρ ≤ ‖a‖/2 := by
      rw [hρcalc]
      linarith [show 1/(8*H) = (1/H)/8 by ring, show 1/(4*H) = (1/H)/4 by ring]
    rw [show originalModelBoxNormalEquation F (n+1) r B γ (p,w)-a =
        (originalModelBoxNormalEquation F (n+1) r B γ (p,w)-originalModelBoxNormalEquation F₀ (n+1) r B γ (p,w)) +
        (originalModelBoxNormalEquation F₀ (n+1) r B γ (p,w)-a) by ring]
    exact (norm_add_le _ _).trans ((add_le_add hb hV).trans hs)
  have hres (p : OriginalComplexNullParameters) (hp : ‖p‖ ≤ R) :
      ‖originalModelBoxNormalEquation F n r B γ (p,0)‖ ≤ L*δ := by
    have hzero : originalModelBoxNormalEquation F₀ n r B γ (p,0) = 0 := by
      rw [haxis _ hn, haxis_zero, hbase, Complex.ofReal_zero]
    simpa only [hzero, sub_zero] using hbnd n hLn p hp 0 (by simp)
  obtain ⟨b, hb, hroot⟩ := hIFT (originalModelBoxNormalEquation F n r B γ) a R ρ hane hR hρ
    (originalModelBoxNormalEquation_analytic F n r B γ _)
    (by
      intro p hp w hw
      rw [(originalModelBoxNormalEquation_deriv F n r B γ p w).deriv]
      exact hderiv p ((show ‖p‖ < R by simpa [Metric.mem_ball, dist_eq_norm] using hp).le)
        w (by simpa [Metric.mem_closedBall, dist_eq_norm] using hw))
    (by
      intro p hp
      have hpn : ‖p‖ ≤ R := (show ‖p‖ < R by simpa [Metric.mem_ball, dist_eq_norm] using hp).le
      have hθ : ρ/(4*H) = (1/H)*ρ/4 := by ring
      exact (hres p hpn).trans (hsmall.trans (hθ ▸
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha hρ.le) (by norm_num))))
  refine ⟨b, hb, ?_⟩
  intro p hp
  have hpn : ‖p‖ ≤ R := (show ‖p‖ < R by simpa [Metric.mem_ball, dist_eq_norm] using hp).le
  obtain ⟨hbound, hdisc, hzero, hunique⟩ := hroot p hp
  refine ⟨hbound.trans ?_, hdisc, hzero, ?_, hunique⟩
  · apply (div_le_iff₀ ha0).mpr
    have hh := (div_le_iff₀ hH').mp ha
    calc
      _ ≤ 2*(L*δ) := mul_le_mul_of_nonneg_left (hres p hpn) (by norm_num)
      _ ≤ (2*(L*δ))*(‖a‖*H) := le_mul_of_one_le_right (by positivity) hh
      _ = _ := by ring
  · have hd := hderiv p hpn (b p) hdisc.le
    have h := norm_sub_norm_le a (originalModelBoxNormalEquation F (n+1) r B γ (p,b p))
    rw [norm_sub_rev] at h
    rw [show 1/(2*H) = (1/H)/2 by ring]
    linarith

end PaperI
