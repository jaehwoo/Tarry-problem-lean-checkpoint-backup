import PaperILean.OriginalModelBoxNormalRoot

/-! The actual slope equation in model parameters, with the correction for
the second derivative of y = s + γ t²/2. -/

noncomputable section
namespace PaperI
open Set Metric

def originalModelBoxDs (f : OriginalComplexNullParameters → ℂ) (p : OriginalComplexNullParameters) : ℂ :=
  fderiv ℂ f p (1,0)

def originalModelBoxDt (f : OriginalComplexNullParameters → ℂ) (p : OriginalComplexNullParameters) : ℂ :=
  fderiv ℂ f p (0,1)

theorem originalModelBoxDs_analytic {f : OriginalComplexNullParameters → ℂ}
    {S : Set OriginalComplexNullParameters} (hf : AnalyticOnNhd ℂ f S) :
    AnalyticOnNhd ℂ (originalModelBoxDs f) S :=
  (ContinuousLinearMap.apply ℂ ℂ ((1,0) : OriginalComplexNullParameters)).comp_analyticOnNhd hf.fderiv

theorem originalModelBoxDt_analytic {f : OriginalComplexNullParameters → ℂ}
    {S : Set OriginalComplexNullParameters} (hf : AnalyticOnNhd ℂ f S) :
    AnalyticOnNhd ℂ (originalModelBoxDt f) S :=
  (ContinuousLinearMap.apply ℂ ℂ ((0,1) : OriginalComplexNullParameters)).comp_analyticOnNhd hf.fderiv

theorem originalModelBoxDs_bound (f : OriginalComplexNullParameters → ℂ)
    (p : OriginalComplexNullParameters) : ‖originalModelBoxDs f p‖ ≤ ‖iteratedFDeriv ℂ 1 f p‖ := by
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero]
  simpa [originalModelBoxDs, Prod.norm_def] using
    (fderiv ℂ f p).le_opNorm ((1,0) : OriginalComplexNullParameters)

theorem originalModelBoxDD_bound (f : OriginalComplexNullParameters → ℂ)
    (p v w : OriginalComplexNullParameters) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hf : DifferentiableAt ℂ (fderiv ℂ f) p) :
    ‖fderiv ℂ (fun q => fderiv ℂ f q v) p w‖ ≤ ‖iteratedFDeriv ℂ 2 f p‖ := by
  have hw' : ‖w‖ ≥ 0 := norm_nonneg _
  have hE : HasFDerivAt (fun q => fderiv ℂ f q v)
      ((ContinuousLinearMap.apply ℂ ℂ v).comp (fderiv ℂ (fderiv ℂ f) p)) p :=
    (ContinuousLinearMap.apply ℂ ℂ v).hasFDerivAt.comp p hf.hasFDerivAt
  rw [hE.fderiv]
  change ‖fderiv ℂ (fderiv ℂ f) p w v‖ ≤ _
  rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero]
  calc
    _ ≤ ‖fderiv ℂ (fderiv ℂ f) p w‖*‖v‖ := (fderiv ℂ (fderiv ℂ f) p w).le_opNorm v
    _ ≤ ‖fderiv ℂ (fderiv ℂ f) p‖*‖w‖*‖v‖ :=
      mul_le_mul_of_nonneg_right ((fderiv ℂ (fderiv ℂ f) p).le_opNorm w) (norm_nonneg _)
    _ ≤ _ := (mul_le_of_le_one_right (mul_nonneg (norm_nonneg (fderiv ℂ (fderiv ℂ f) p)) hw') hv).trans
      (mul_le_of_le_one_right (norm_nonneg (fderiv ℂ (fderiv ℂ f) p)) hw)

def originalModelBoxSlopeEquation (b : OriginalComplexNullParameters → ℂ)
    (r B γ : ℝ) (w : OriginalComplexNullParameters × ℂ) : ℂ :=
  originalModelBoxDt (originalModelBoxDt b) w.1 - (γ : ℂ)*originalModelBoxDs b w.1 +
    2*w.2*((B : ℂ) + originalModelBoxDt (originalModelBoxDs b) w.1) +
    w.2^2*((r : ℂ) + originalModelBoxDs (originalModelBoxDs b) w.1)

theorem originalModelBoxSlopeEquation_analytic (b : OriginalComplexNullParameters → ℂ)
    (r B γ R ρ : ℝ) (hb : AnalyticOnNhd ℂ b (ball 0 R)) :
    AnalyticOnNhd ℂ (originalModelBoxSlopeEquation b r B γ) (scalarImplicitDomain R ρ) := by
  have hmaps : MapsTo (fun p : OriginalComplexNullParameters × ℂ => p.1)
      (scalarImplicitDomain R ρ) (ball 0 R) := fun _ hp => hp.1
  have hs := (originalModelBoxDs_analytic hb).comp analyticOnNhd_fst hmaps
  have htt := (originalModelBoxDt_analytic (originalModelBoxDt_analytic hb)).comp analyticOnNhd_fst hmaps
  have hst := (originalModelBoxDt_analytic (originalModelBoxDs_analytic hb)).comp analyticOnNhd_fst hmaps
  have hss := (originalModelBoxDs_analytic (originalModelBoxDs_analytic hb)).comp analyticOnNhd_fst hmaps
  exact ((htt.sub (analyticOnNhd_const.mul hs)).add
    ((analyticOnNhd_const.mul analyticOnNhd_snd).mul (analyticOnNhd_const.add hst))).add
      ((analyticOnNhd_snd.pow 2).mul (analyticOnNhd_const.add hss))

theorem originalModelBoxSlopeEquation_deriv (b : OriginalComplexNullParameters → ℂ)
    (r B γ : ℝ) (p : OriginalComplexNullParameters) (w : ℂ) :
    HasDerivAt (fun u => originalModelBoxSlopeEquation b r B γ (p,u))
      (2*((B : ℂ) + originalModelBoxDt (originalModelBoxDs b) p) +
        2*w*((r : ℂ) + originalModelBoxDs (originalModelBoxDs b) p)) w := by
  unfold originalModelBoxSlopeEquation
  have h := ((hasDerivAt_const w (originalModelBoxDt (originalModelBoxDt b) p -
    (γ : ℂ)*originalModelBoxDs b p)).add
      (((hasDerivAt_id w).const_mul 2).mul_const ((B : ℂ) + originalModelBoxDt (originalModelBoxDs b) p))).add
        (((hasDerivAt_id w).pow 2).mul_const ((r : ℂ) + originalModelBoxDs (originalModelBoxDs b) p))
  simpa using h

def originalModelBoxSlopeRadius (H : ℝ) : ℝ := 1/(16*H^2)

theorem originalModelBox_slope_root (hIFT : PublishedQuantitativeHolomorphicImplicitFunction)
    (b : OriginalComplexNullParameters → ℂ) (r B γ H R ε : ℝ)
    (hH : 1 ≤ H) (hR : 0 < R) (hε : 0 ≤ ε) (hr : |r| ≤ H) (hγ : |γ| ≤ H)
    (hB : 1/H ≤ |B|) (hb : AnalyticOnNhd ℂ b (ball 0 R))
    (hjet : ∀ p ∈ ball (0 : OriginalComplexNullParameters) R, ∀ n ∈ ({1,2} : Finset ℕ),
      ‖iteratedFDeriv ℂ n b p‖ ≤ ε)
    (hsmall : (1+H)*ε ≤ originalModelBoxSlopeRadius H / (4*H)) :
    ∃ d : OriginalComplexNullParameters → ℂ, AnalyticOnNhd ℂ d (ball 0 R) ∧
      ∀ p ∈ ball (0 : OriginalComplexNullParameters) R,
        ‖d p‖ ≤ H*(1+H)*ε ∧ ‖d p‖ < originalModelBoxSlopeRadius H ∧
        originalModelBoxSlopeEquation b r B γ (p,d p) = 0 ∧
        1/H ≤ ‖2*((B : ℂ) + originalModelBoxDt (originalModelBoxDs b) p) +
          2*d p*((r : ℂ) + originalModelBoxDs (originalModelBoxDs b) p)‖ ∧
        (∀ w : ℂ, ‖w‖ ≤ originalModelBoxSlopeRadius H →
          originalModelBoxSlopeEquation b r B γ (p,w) = 0 → w = d p) := by
  let ρ := originalModelBoxSlopeRadius H
  let a : ℂ := 2*(B : ℂ)
  have hH' : 0 < H := by linarith
  have hρ : 0 < ρ := by dsimp [ρ, originalModelBoxSlopeRadius]; positivity
  have hρ1 : ρ ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 16*H^2)).mpr
    nlinarith
  have ha : 2/H ≤ ‖a‖ := by
    simp [a, norm_mul, Real.norm_eq_abs]
    linarith [show 2/H = 2*(1/H) by ring]
  have ha0 : 0 < ‖a‖ := (by positivity : 0 < 2/H).trans_le ha
  have hr' : ‖(r : ℂ)‖ ≤ H := by simpa [Real.norm_eq_abs] using hr
  have hγ' : ‖(γ : ℂ)‖ ≤ H := by simpa [Real.norm_eq_abs] using hγ
  have hεsmall : ε ≤ 1/(4*H) := by
    exact (le_mul_of_one_le_left hε (by linarith : 1 ≤ 1+H)).trans
      (hsmall.trans (div_le_div_of_nonneg_right hρ1 (by positivity)))
  have hδcalc : H*ρ = 1/(16*H) := by dsimp [ρ, originalModelBoxSlopeRadius]; field_simp; ring
  have hjets (p : OriginalComplexNullParameters) (hp : p ∈ ball (0 : OriginalComplexNullParameters) R) :
      ‖originalModelBoxDs b p‖ ≤ ε ∧ ‖originalModelBoxDt (originalModelBoxDt b) p‖ ≤ ε ∧
      ‖originalModelBoxDt (originalModelBoxDs b) p‖ ≤ ε ∧
      ‖originalModelBoxDs (originalModelBoxDs b) p‖ ≤ ε := by
    have h1 := hjet p hp 1 (by simp)
    have h2 := hjet p hp 2 (by simp)
    have hdf := (hb.fderiv p hp).differentiableAt
    exact ⟨(originalModelBoxDs_bound b p).trans h1,
      (originalModelBoxDD_bound b p (0,1) (0,1) (by simp [Prod.norm_def]) (by simp [Prod.norm_def]) hdf).trans h2,
      (originalModelBoxDD_bound b p (1,0) (0,1) (by simp [Prod.norm_def]) (by simp [Prod.norm_def]) hdf).trans h2,
      (originalModelBoxDD_bound b p (1,0) (1,0) (by simp [Prod.norm_def]) (by simp [Prod.norm_def]) hdf).trans h2⟩
  have hres (p : OriginalComplexNullParameters) (hp : p ∈ ball (0 : OriginalComplexNullParameters) R) :
      ‖originalModelBoxSlopeEquation b r B γ (p,0)‖ ≤ (1+H)*ε := by
    obtain ⟨hs, htt, _, _⟩ := hjets p hp
    simp only [originalModelBoxSlopeEquation, mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero]
    apply (norm_sub_le _ _).trans
    rw [norm_mul, add_mul, one_mul]
    exact add_le_add htt (mul_le_mul hγ' hs (norm_nonneg _) hH'.le)
  have hderiv (p : OriginalComplexNullParameters) (hp : p ∈ ball (0 : OriginalComplexNullParameters) R)
      (w : ℂ) (hw : ‖w‖ ≤ ρ) :
      ‖2*((B : ℂ)+originalModelBoxDt (originalModelBoxDs b) p) +
        2*w*((r : ℂ)+originalModelBoxDs (originalModelBoxDs b) p)-a‖ ≤ ‖a‖/2 := by
    obtain ⟨_, _, hst, hss⟩ := hjets p hp
    have hn2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [show 2*((B : ℂ)+originalModelBoxDt (originalModelBoxDs b) p) +
        2*w*((r : ℂ)+originalModelBoxDs (originalModelBoxDs b) p)-a =
        2*originalModelBoxDt (originalModelBoxDs b) p +
        2*w*((r : ℂ)+originalModelBoxDs (originalModelBoxDs b) p) by dsimp [a]; ring]
    calc
      _ ≤ 2*ε + 2*ρ*(H+ε) := by
        apply (norm_add_le _ _).trans
        simp only [norm_mul, hn2]
        exact add_le_add (mul_le_mul_of_nonneg_left hst (by norm_num))
          (mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num))
            ((norm_add_le _ _).trans (add_le_add hr' hss)) (norm_nonneg _) (by positivity))
      _ ≤ ‖a‖/2 := by
        have hρε := mul_le_of_le_one_left hε hρ1
        have hεstrong : 2*ε ≤ 1/(4*H) := by
          have hh := (mul_le_mul_of_nonneg_right (show 2 ≤ 1+H by linarith) hε).trans hsmall
          exact hh.trans (div_le_div_of_nonneg_right hρ1 (by positivity))
        rw [show 2*ρ*(H+ε) = 2*(H*ρ)+2*(ρ*ε) by ring, hδcalc]
        linarith [show 1/(16*H) = (1/H)/16 by ring, show 1/(4*H) = (1/H)/4 by ring,
          show 2/H = 2*(1/H) by ring]
  obtain ⟨d, hd, hroot⟩ := hIFT (originalModelBoxSlopeEquation b r B γ) a R ρ
    (norm_pos_iff.mp ha0) hR hρ (originalModelBoxSlopeEquation_analytic b r B γ R (ρ+1) hb)
    (by
      intro p hp w hw
      rw [(originalModelBoxSlopeEquation_deriv b r B γ p w).deriv]
      exact hderiv p hp w (by simpa [Metric.mem_closedBall, dist_eq_norm] using hw))
    (by
      intro p hp
      exact (hres p hp).trans (hsmall.trans (by
        rw [show ρ/(4*H) = (1/H)*ρ/4 by ring]
        have ha' : 1/H ≤ ‖a‖ := by linarith [show 2/H = 2*(1/H) by ring]
        gcongr)))
  refine ⟨d, hd, ?_⟩
  intro p hp
  obtain ⟨hbound, hdisc, hzero, hunique⟩ := hroot p hp
  refine ⟨hbound.trans ?_, hdisc, hzero, ?_, hunique⟩
  · apply (div_le_iff₀ ha0).mpr
    have hh := (div_le_iff₀ hH').mp ha
    calc
      _ ≤ 2*((1+H)*ε) := mul_le_mul_of_nonneg_left (hres p hp) (by norm_num)
      _ ≤ (‖a‖*H)*((1+H)*ε) := mul_le_mul_of_nonneg_right hh (by positivity)
      _ = _ := by ring
  · have hd := hderiv p hp (d p) hdisc.le
    have h := norm_sub_norm_le a (2*((B : ℂ)+originalModelBoxDt (originalModelBoxDs b) p) +
      2*d p*((r : ℂ)+originalModelBoxDs (originalModelBoxDs b) p))
    rw [norm_sub_rev] at h
    linarith [show 2/H = 2*(1/H) by ring]

end PaperI
