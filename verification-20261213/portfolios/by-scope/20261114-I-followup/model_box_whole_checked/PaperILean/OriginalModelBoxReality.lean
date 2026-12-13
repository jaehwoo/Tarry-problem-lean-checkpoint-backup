import PaperILean.OriginalModelBoxRealGraph

/-! The two unique selected complex roots restrict to the actual real sheet. -/

noncomputable section
namespace PaperI
open Set Metric Filter
open scoped Topology

theorem originalComplexNormal_conj {k : ℕ} (F : CoefficientSpace k) (n : ℕ) (x : Fin 3 → ℂ) :
    originalComplexNormal F n (fun i => star (x i)) = star (originalComplexNormal F n x) := by
  simp only [originalComplexNormal_sum]
  simp [star_sum, star_mul, star_prod, star_pow, mul_comm]

theorem originalModelBoxNormalEquation_conj_real {k : ℕ} (F : CoefficientSpace k) (n : ℕ)
    (r B γ : ℝ) (p : OriginalRealNullParameters) (w : ℂ) :
    originalModelBoxNormalEquation F n r B γ (originalNullRealEmbedding p,star w) =
      star (originalModelBoxNormalEquation F n r B γ (originalNullRealEmbedding p,w)) := by
  unfold originalModelBoxNormalEquation
  rw [← originalComplexNormal_conj]
  congr 1
  funext i
  fin_cases i <;> simp [originalNullModelFiber, originalNullModelCenter, originalNullModelParameters,
    originalNullRealEmbedding, star_add, star_mul, star_div, star_pow, mul_comm]

theorem originalNullNormalRoot_real {k : ℕ} (F : CoefficientSpace k) (n : ℕ)
    (b : OriginalComplexNullParameters → ℂ) (r B γ R ρ : ℝ)
    (hroot : ∀ p ∈ ball (0 : OriginalComplexNullParameters) R,
      ‖b p‖ < ρ ∧ originalModelBoxNormalEquation F n r B γ (p,b p) = 0 ∧
        (∀ w : ℂ, ‖w‖ ≤ ρ → originalModelBoxNormalEquation F n r B γ (p,w) = 0 → w = b p))
    (p : OriginalRealNullParameters) (hp : p ∈ ball 0 R) :
    (originalNullRealRestriction b p : ℂ) = b (originalNullRealEmbedding p) := by
  have hpe : originalNullRealEmbedding p ∈ ball (0 : OriginalComplexNullParameters) R := by
    simpa only [Metric.mem_ball, dist_zero_right, originalNullRealEmbedding_norm] using hp
  obtain ⟨hb,heq,hu⟩ := hroot _ hpe
  apply Complex.conj_eq_iff_re.mp
  exact hu (star (b (originalNullRealEmbedding p))) (by simpa using hb.le)
    (by rw [originalModelBoxNormalEquation_conj_real, heq, star_zero])

theorem originalNullRestriction_realDeriv_cast (f : OriginalComplexNullParameters → ℂ) (R : ℝ)
    (hf : AnalyticOnNhd ℂ f (ball 0 R))
    (hr : ∀ p ∈ ball (0 : OriginalRealNullParameters) R, (originalNullRealRestriction f p : ℂ) =
      f (originalNullRealEmbedding p)) (p : OriginalRealNullParameters) (hp : p ∈ ball 0 R)
    (v : OriginalRealNullParameters) :
    (fderiv ℝ (originalNullRealRestriction f) p v : ℂ) =
      fderiv ℂ f (originalNullRealEmbedding p) (originalNullRealEmbedding v) := by
  have hpe : originalNullRealEmbedding p ∈ ball (0 : OriginalComplexNullParameters) R := by
    simpa only [Metric.mem_ball, dist_zero_right, originalNullRealEmbedding_norm] using hp
  have he : (fun q : OriginalRealNullParameters => (originalNullRealRestriction f q : ℂ)) =ᶠ[𝓝 p]
      (fun q => f (originalNullRealEmbedding q)) := by
    filter_upwards [isOpen_ball.mem_nhds hp] with q hq
    exact hr q hq
  have hR := (originalNullRestriction_analytic_contDiffAt f R hf hp).differentiableAt (by norm_num)
  have hl := Complex.ofRealCLM.hasFDerivAt.comp p hR.hasFDerivAt
  have hD := ((hf _ hpe).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp p
    originalNullRealEmbedding.hasFDerivAt
  change HasFDerivAt (fun q : OriginalRealNullParameters => (originalNullRealRestriction f q : ℂ)) _ p at hl
  change HasFDerivAt (fun q : OriginalRealNullParameters => f (originalNullRealEmbedding q)) _ p at hD
  have hh := hl.fderiv.symm.trans (he.fderiv_eq.trans hD.fderiv)
  exact congrArg (fun L : OriginalRealNullParameters →L[ℝ] ℂ => L v) hh

theorem originalNullPartial_roots_real (f : OriginalComplexNullParameters → ℂ) (R : ℝ)
    (hf : AnalyticOnNhd ℂ f (ball 0 R))
    (hr : ∀ p ∈ ball (0 : OriginalRealNullParameters) R, (originalNullRealRestriction f p : ℂ) =
      f (originalNullRealEmbedding p)) :
    (∀ p ∈ ball (0 : OriginalRealNullParameters) R,
      (originalNullRealRestriction (originalModelBoxDs f) p : ℂ) = originalModelBoxDs f (originalNullRealEmbedding p)) ∧
    (∀ p ∈ ball (0 : OriginalRealNullParameters) R,
      (originalNullRealRestriction (originalModelBoxDt f) p : ℂ) = originalModelBoxDt f (originalNullRealEmbedding p)) := by
  have hpe (p : OriginalRealNullParameters) (hp : p ∈ ball 0 R) :
      originalNullRealEmbedding p ∈ ball (0 : OriginalComplexNullParameters) R := by
    simpa only [Metric.mem_ball, dist_zero_right, originalNullRealEmbedding_norm] using hp
  constructor
  · intro p hp
    rw [← originalNullRealDs_restrict f (hf _ (hpe p hp)).differentiableAt]
    simpa [originalNullRealDs, originalModelBoxDs, originalNullRealEmbedding] using
      originalNullRestriction_realDeriv_cast f R hf hr p hp (1,0)
  · intro p hp
    rw [← originalNullRealDt_restrict f (hf _ (hpe p hp)).differentiableAt]
    simpa [originalNullRealDt, originalModelBoxDt, originalNullRealEmbedding] using
      originalNullRestriction_realDeriv_cast f R hf hr p hp (0,1)

theorem originalNullSlopeEquation_real_polynomial (b : OriginalComplexNullParameters → ℂ)
    (r B γ R : ℝ) (hb : AnalyticOnNhd ℂ b (ball 0 R))
    (hr : ∀ p ∈ ball (0 : OriginalRealNullParameters) R, (originalNullRealRestriction b p : ℂ) =
      b (originalNullRealEmbedding p)) (p : OriginalRealNullParameters) (hp : p ∈ ball 0 R) (w : ℂ) :
    originalModelBoxSlopeEquation b r B γ (originalNullRealEmbedding p,w) =
      ((originalNullRealDt (originalNullRealDt (originalNullRealRestriction b)) p : ℝ) : ℂ) -
        (γ : ℂ)*(originalNullRealDs (originalNullRealRestriction b) p : ℂ) +
      2*w*((B + originalNullRealDt (originalNullRealDs (originalNullRealRestriction b)) p : ℝ) : ℂ) +
      w^2*((r + originalNullRealDs (originalNullRealDs (originalNullRealRestriction b)) p : ℝ) : ℂ) := by
  obtain ⟨hs,ht⟩ := originalNullPartial_roots_real b R hb hr
  obtain ⟨hss,hst⟩ := originalNullPartial_roots_real (originalModelBoxDs b) R
    (originalModelBoxDs_analytic hb) hs
  obtain ⟨_,htt⟩ := originalNullPartial_roots_real (originalModelBoxDt b) R
    (originalModelBoxDt_analytic hb) ht
  have hpe : originalNullRealEmbedding p ∈ ball (0 : OriginalComplexNullParameters) R := by
    simpa only [Metric.mem_ball, dist_zero_right, originalNullRealEmbedding_norm] using hp
  obtain ⟨h₁,h₂,h₃⟩ := originalNullRealDD_restrict b R hb p hp
  unfold originalModelBoxSlopeEquation
  rw [h₁,h₂,h₃, originalNullRealDs_restrict b (hb _ hpe).differentiableAt]
  push_cast
  rw [hs p hp, hss p hp, hst p hp, htt p hp]

theorem originalNullSlopeRoot_real (b d : OriginalComplexNullParameters → ℂ)
    (r B γ R ρ : ℝ) (hb : AnalyticOnNhd ℂ b (ball 0 R))
    (hr : ∀ p ∈ ball (0 : OriginalRealNullParameters) R, (originalNullRealRestriction b p : ℂ) =
      b (originalNullRealEmbedding p))
    (hroot : ∀ p ∈ ball (0 : OriginalComplexNullParameters) R,
      ‖d p‖ < ρ ∧ originalModelBoxSlopeEquation b r B γ (p,d p) = 0 ∧
        (∀ w : ℂ, ‖w‖ ≤ ρ → originalModelBoxSlopeEquation b r B γ (p,w) = 0 → w = d p))
    (p : OriginalRealNullParameters) (hp : p ∈ ball 0 R) :
    (originalNullRealRestriction d p : ℂ) = d (originalNullRealEmbedding p) := by
  have hpe : originalNullRealEmbedding p ∈ ball (0 : OriginalComplexNullParameters) R := by
    simpa only [Metric.mem_ball, dist_zero_right, originalNullRealEmbedding_norm] using hp
  obtain ⟨hd,heq,hu⟩ := hroot _ hpe
  apply Complex.conj_eq_iff_re.mp
  apply hu _ (by simpa using hd.le)
  have h := congrArg (star : ℂ → ℂ) heq
  rw [originalNullSlopeEquation_real_polynomial b r B γ R hb hr p hp] at h ⊢
  simp [star_add, star_sub, star_mul, star_pow] at h
  push_cast
  linear_combination h

theorem originalNullModelCenter_partials (r B γ : ℝ) (p : OriginalRealNullParameters) :
    let c := fun w : OriginalRealNullParameters => originalNullModelCenter r B γ w.1 w.2
    originalNullRealDs c p = r*p.1+B*p.2 ∧
    originalNullRealDt c p = B*p.1+B*γ*p.2^2/2 := by
  dsimp only
  let s := ContinuousLinearMap.fst ℝ ℝ ℝ
  let t := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hs := s.hasFDerivAt (x := p)
  have ht := t.hasFDerivAt (x := p)
  have h := (((hs.mul hs).const_mul (r/2)).add ((hs.mul ht).const_mul B)).add
    (((ht.mul ht).mul ht).const_mul (B*γ/6))
  have he : (fun w : OriginalRealNullParameters =>
      (r/2)*(s w*s w)+ B*(s w*t w)+(B*γ/6)*(t w*t w*t w)) =
      (fun w : OriginalRealNullParameters => originalNullModelCenter r B γ w.1 w.2) := by
    funext w
    change (r/2)*(w.1*w.1)+ B*(w.1*w.2)+(B*γ/6)*(w.2*w.2*w.2) = _
    unfold originalNullModelCenter
    ring
  rw [he] at h
  constructor
  · rw [originalNullRealDs, h.fderiv]
    simp [s,t]
    ring
  · rw [originalNullRealDt, h.fderiv]
    simp [s,t]
    ring

theorem originalNullModelCenter_contDiff (r B γ : ℝ) : ContDiff ℝ 2
    (fun w : OriginalRealNullParameters => originalNullModelCenter r B γ w.1 w.2) := by
  have hs : ContDiff ℝ 2 (fun w : OriginalRealNullParameters => w.1) := contDiff_fst
  have ht : ContDiff ℝ 2 (fun w : OriginalRealNullParameters => w.2) := contDiff_snd
  unfold originalNullModelCenter
  exact (((contDiff_const.mul (hs.pow 2)).div_const _).add ((contDiff_const.mul hs).mul ht)).add
    (((contDiff_const.mul contDiff_const).mul (ht.pow 3)).div_const _)

theorem originalNullModelGraph_partials (r B γ R : ℝ) (b : OriginalComplexNullParameters → ℂ)
    (hb : AnalyticOnNhd ℂ b (ball 0 R)) (p : OriginalRealNullParameters) (hp : p ∈ ball 0 R) :
    let x := originalNullModelGraph r B γ b
    let u := originalNullRealRestriction b
    originalNullRealDs x p = r*p.1+B*p.2+originalNullRealDs u p ∧
    originalNullRealDt x p = B*p.1+B*γ*p.2^2/2+originalNullRealDt u p ∧
    originalNullRealDs (originalNullRealDs x) p = r+originalNullRealDs (originalNullRealDs u) p ∧
    originalNullRealDt (originalNullRealDs x) p = B+originalNullRealDt (originalNullRealDs u) p ∧
    originalNullRealDt (originalNullRealDt x) p - γ*originalNullRealDs x p =
      originalNullRealDt (originalNullRealDt u) p - γ*originalNullRealDs u p - r*γ*p.1 := by
  dsimp only
  let u := originalNullRealRestriction b
  let E := fun w : OriginalRealNullParameters => r*w.1+B*w.2
  let G := fun w : OriginalRealNullParameters => B*w.1+B*γ*w.2^2/2
  have h_first (q : OriginalRealNullParameters) (hq : q ∈ ball 0 R) :
      originalNullRealDs (originalNullModelGraph r B γ b) q = E q+originalNullRealDs u q ∧
      originalNullRealDt (originalNullModelGraph r B γ b) q = G q+originalNullRealDt u q := by
    have hu := (originalNullRestriction_analytic_contDiffAt b R hb hq).differentiableAt (by norm_num)
    have hc := ((originalNullModelCenter_contDiff r B γ).differentiable (by norm_num)) q
    have hs := originalNullModelCenter_partials r B γ q
    dsimp only at hs
    constructor
    · change fderiv ℝ (fun q => originalNullModelCenter r B γ q.1 q.2 + u q) q (1,0) = _
      rw [fderiv_add hc hu, ContinuousLinearMap.add_apply]
      exact congrArg (fun a => a+originalNullRealDs u q) hs.1
    · change fderiv ℝ (fun q => originalNullModelCenter r B γ q.1 q.2 + u q) q (0,1) = _
      rw [fderiv_add hc hu, ContinuousLinearMap.add_apply]
      exact congrArg (fun a => a+originalNullRealDt u q) hs.2
  have huD : ContDiffAt ℝ 1 (fderiv ℝ u) p :=
    (originalNullRestriction_analytic_contDiffAt b R hb hp).fderiv_right (m := 1) (by norm_num)
  have hsu : DifferentiableAt ℝ (originalNullRealDs u) p :=
    (huD.clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have htu : DifferentiableAt ℝ (originalNullRealDt u) p :=
    (huD.clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hEs : HasFDerivAt E (r • ContinuousLinearMap.fst ℝ ℝ ℝ + B • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul r).add
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul B)
  have hGt : HasFDerivAt G (B • ContinuousLinearMap.fst ℝ ℝ ℝ +
      ((B*γ/2) * (p.2+p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have ht := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)
    have h := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul B).add
      ((ht.mul ht).const_mul (B*γ/2))
    convert h using 1
    · funext q
      dsimp [G]
      change B*q.1+B*γ*q.2^2/2=B*q.1+(B*γ/2)*(q.2*q.2)
      ring
    · apply ContinuousLinearMap.ext
      intro z
      simp
      ring
  have hs : originalNullRealDs (originalNullModelGraph r B γ b) =ᶠ[𝓝 p]
      (fun q => E q+originalNullRealDs u q) := by
    filter_upwards [isOpen_ball.mem_nhds hp] with q hq
    exact (h_first q hq).1
  have ht : originalNullRealDt (originalNullModelGraph r B γ b) =ᶠ[𝓝 p]
      (fun q => G q+originalNullRealDt u q) := by
    filter_upwards [isOpen_ball.mem_nhds hp] with q hq
    exact (h_first q hq).2
  refine ⟨(h_first p hp).1,(h_first p hp).2,?_,?_,?_⟩
  · rw [originalNullRealDs, hs.fderiv_eq, fderiv_add hEs.differentiableAt hsu, hEs.fderiv]
    simp [originalNullRealDs]
    rfl
  · rw [originalNullRealDt, hs.fderiv_eq, fderiv_add hEs.differentiableAt hsu, hEs.fderiv]
    simp [originalNullRealDt]
    rfl
  · rw [(h_first p hp).1, originalNullRealDt, ht.fderiv_eq, fderiv_add hGt.differentiableAt htu, hGt.fderiv]
    simp [E, originalNullRealDt]
    ring

theorem originalNullSlopeEquation_cartesian (b : OriginalComplexNullParameters → ℂ)
    (r B γ R : ℝ) (hrγ : r*γ = 0) (hb : AnalyticOnNhd ℂ b (ball 0 R))
    (hr : ∀ p ∈ ball (0 : OriginalRealNullParameters) R, (originalNullRealRestriction b p : ℂ) =
      b (originalNullRealEmbedding p)) (p : OriginalRealNullParameters) (hp : p ∈ ball 0 R) (η : ℝ) :
    let q := originalNullModelParameters γ p
    let c := originalNullCartesianGraph r B γ b
    let d := γ*p.2+η
    originalModelBoxSlopeEquation b r B γ (originalNullRealEmbedding p,(η : ℂ)) =
      ((originalNullRealDt (originalNullRealDt c) q + 2*d*originalNullRealDt (originalNullRealDs c) q +
        d^2*originalNullRealDs (originalNullRealDs c) q : ℝ) : ℂ) := by
  dsimp only
  let q := originalNullModelParameters γ p
  have hgraph : ContDiffAt ℝ 2 (originalNullModelGraph r B γ b) p :=
    (originalNullModelCenter_contDiff r B γ).contDiffAt.add
      (originalNullRestriction_analytic_contDiffAt _ R hb hp)
  have hc := originalNullCartesian_slopeDerivative γ (originalNullModelGraph r B γ b) q
    (by simpa [q] using hgraph) (γ*p.2+η)
  dsimp only at hc
  have hq : q.2 = p.2 := rfl
  rw [hq, originalNullCartesianParameters_model] at hc
  rw [show γ*p.2+η-γ*p.2=η by ring] at hc
  change originalModelBoxSlopeEquation b r B γ (originalNullRealEmbedding p,(η:ℂ)) =
      ((originalNullRealDt (originalNullRealDt (fun v => originalNullModelGraph r B γ b
        (originalNullCartesianParameters γ v))) q + 2*(γ*p.2+η)*originalNullRealDt
        (originalNullRealDs (fun v => originalNullModelGraph r B γ b (originalNullCartesianParameters γ v))) q +
        (γ*p.2+η)^2*originalNullRealDs (originalNullRealDs (fun v => originalNullModelGraph r B γ b
          (originalNullCartesianParameters γ v))) q : ℝ) : ℂ)
  rw [hc, originalNullSlopeEquation_real_polynomial b r B γ R hb hr p hp]
  obtain ⟨_,_,hss,hst,htt⟩ := originalNullModelGraph_partials r B γ R b hb p hp
  rw [hst,hss,htt,hrγ,zero_mul,sub_zero]
  push_cast
  rfl

theorem originalNullNormalEquation_cartesian {k : ℕ} (F : CoefficientSpace k) (n : ℕ)
    (b : OriginalComplexNullParameters → ℂ) (r B γ : ℝ) (p : OriginalRealNullParameters)
    (hr : (originalNullRealRestriction b p : ℂ) = b (originalNullRealEmbedding p)) :
    originalModelBoxNormalEquation F n r B γ (originalNullRealEmbedding p,b (originalNullRealEmbedding p)) =
      (originalNormalPhase F n ![originalNullModelGraph r B γ b p,
          (originalNullModelParameters γ p).1,p.2] : ℂ) := by
  rw [← hr]
  unfold originalModelBoxNormalEquation
  have hfib : originalNullModelFiber (r : ℂ) (B : ℂ) (γ : ℂ) (originalNullRealEmbedding p)
      ((originalNullRealRestriction b p : ℝ) : ℂ) = fun i : Fin 3 =>
        ((![originalNullModelGraph r B γ b p,(originalNullModelParameters γ p).1,p.2] : PhysicalSpace) i : ℂ) := by
    funext i
    fin_cases i <;> simp [originalNullModelFiber, originalNullRealEmbedding, originalNullModelGraph,
      originalNullModelCenter, originalNullModelParameters] <;> ring
  rw [hfib, originalComplexNormal_real]

end PaperI
