import PaperILean.OriginalModelBoxComplexRoots
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Real graph identities for the actual selected slope equation. -/

noncomputable section
namespace PaperI
open Set Metric Filter
open scoped Topology

abbrev OriginalRealNullParameters := ℝ × ℝ

def originalNullRealEmbedding : OriginalRealNullParameters →L[ℝ] OriginalComplexNullParameters :=
  Complex.ofRealCLM.prodMap Complex.ofRealCLM

def originalNullRealRestriction (f : OriginalComplexNullParameters → ℂ) (p : OriginalRealNullParameters) : ℝ :=
  (f (originalNullRealEmbedding p)).re

def originalNullRealDs (f : OriginalRealNullParameters → ℝ) (p : OriginalRealNullParameters) : ℝ :=
  fderiv ℝ f p (1,0)

def originalNullRealDt (f : OriginalRealNullParameters → ℝ) (p : OriginalRealNullParameters) : ℝ :=
  fderiv ℝ f p (0,1)

theorem originalNullRealEmbedding_norm (p : OriginalRealNullParameters) : ‖originalNullRealEmbedding p‖ = ‖p‖ := by
  simp [originalNullRealEmbedding, Prod.norm_def]

theorem originalNullRestriction_deriv (f : OriginalComplexNullParameters → ℂ) (p v : OriginalRealNullParameters)
    (hf : DifferentiableAt ℂ f (originalNullRealEmbedding p)) :
    fderiv ℝ (originalNullRealRestriction f) p v =
      (fderiv ℂ f (originalNullRealEmbedding p) (originalNullRealEmbedding v)).re := by
  have h₁ := (hf.hasFDerivAt.restrictScalars ℝ).comp p originalNullRealEmbedding.hasFDerivAt
  have h₂ : HasFDerivAt (originalNullRealRestriction f)
      (Complex.reCLM.comp (((fderiv ℂ f (originalNullRealEmbedding p)).restrictScalars ℝ).comp
        originalNullRealEmbedding)) p := Complex.reCLM.hasFDerivAt.comp p h₁
  rw [h₂.fderiv]
  rfl

theorem originalNullRealDs_restrict (f : OriginalComplexNullParameters → ℂ) {p : OriginalRealNullParameters}
    (hf : DifferentiableAt ℂ f (originalNullRealEmbedding p)) :
    originalNullRealDs (originalNullRealRestriction f) p = originalNullRealRestriction (originalModelBoxDs f) p := by
  rw [originalNullRealDs, originalNullRestriction_deriv f p (1,0) hf]
  simp [originalNullRealRestriction, originalModelBoxDs, originalNullRealEmbedding]

theorem originalNullRealDt_restrict (f : OriginalComplexNullParameters → ℂ) {p : OriginalRealNullParameters}
    (hf : DifferentiableAt ℂ f (originalNullRealEmbedding p)) :
    originalNullRealDt (originalNullRealRestriction f) p = originalNullRealRestriction (originalModelBoxDt f) p := by
  rw [originalNullRealDt, originalNullRestriction_deriv f p (0,1) hf]
  simp [originalNullRealRestriction, originalModelBoxDt, originalNullRealEmbedding]

theorem originalNullRealDD_restrict (f : OriginalComplexNullParameters → ℂ) (R : ℝ)
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) (p : OriginalRealNullParameters) (hp : p ∈ ball 0 R) :
    originalNullRealDs (originalNullRealDs (originalNullRealRestriction f)) p =
      originalNullRealRestriction (originalModelBoxDs (originalModelBoxDs f)) p ∧
    originalNullRealDt (originalNullRealDs (originalNullRealRestriction f)) p =
      originalNullRealRestriction (originalModelBoxDt (originalModelBoxDs f)) p ∧
    originalNullRealDt (originalNullRealDt (originalNullRealRestriction f)) p =
      originalNullRealRestriction (originalModelBoxDt (originalModelBoxDt f)) p := by
  have hmaps (q : OriginalRealNullParameters) (hq : q ∈ ball 0 R) :
      originalNullRealEmbedding q ∈ ball (0 : OriginalComplexNullParameters) R := by
    simpa only [Metric.mem_ball, dist_zero_right, originalNullRealEmbedding_norm] using hq
  have hnear : ∀ᶠ q : OriginalRealNullParameters in 𝓝 p, q ∈ ball (0 : OriginalRealNullParameters) R :=
    isOpen_ball.mem_nhds hp
  have hs : originalNullRealDs (originalNullRealRestriction f) =ᶠ[𝓝 p]
      originalNullRealRestriction (originalModelBoxDs f) := by
    filter_upwards [hnear] with q hq
    exact originalNullRealDs_restrict f (hf _ (hmaps q hq)).differentiableAt
  have ht : originalNullRealDt (originalNullRealRestriction f) =ᶠ[𝓝 p]
      originalNullRealRestriction (originalModelBoxDt f) := by
    filter_upwards [hnear] with q hq
    exact originalNullRealDt_restrict f (hf _ (hmaps q hq)).differentiableAt
  refine ⟨?_,?_,?_⟩
  · rw [originalNullRealDs, hs.fderiv_eq]
    exact originalNullRealDs_restrict _ ((originalModelBoxDs_analytic hf) _ (hmaps p hp)).differentiableAt
  · rw [originalNullRealDt, hs.fderiv_eq]
    exact originalNullRealDt_restrict _ ((originalModelBoxDs_analytic hf) _ (hmaps p hp)).differentiableAt
  · rw [originalNullRealDt, ht.fderiv_eq]
    exact originalNullRealDt_restrict _ ((originalModelBoxDt_analytic hf) _ (hmaps p hp)).differentiableAt

theorem originalNullRestriction_analytic_contDiffAt (f : OriginalComplexNullParameters → ℂ)
    (R : ℝ) (h : AnalyticOnNhd ℂ f (ball 0 R)) {p : OriginalRealNullParameters}
    (hp : p ∈ ball 0 R) : ContDiffAt ℝ 2 (originalNullRealRestriction f) p := by
  have hpe : originalNullRealEmbedding p ∈ ball (0 : OriginalComplexNullParameters) R := by
    simpa only [Metric.mem_ball, dist_zero_right, originalNullRealEmbedding_norm] using hp
  have hC : ContDiffAt ℂ 2 f (originalNullRealEmbedding p) := (h _ hpe).contDiffAt
  exact Complex.reCLM.contDiff.contDiffAt.comp p
    ((hC.restrict_scalars ℝ).comp p originalNullRealEmbedding.contDiff.contDiffAt)

def originalNullCartesianParameters (γ : ℝ) (p : OriginalRealNullParameters) : OriginalRealNullParameters :=
  (p.1 - γ*p.2^2/2,p.2)

@[simp] theorem originalNullCartesianParameters_model (γ : ℝ) (p : OriginalRealNullParameters) :
    originalNullCartesianParameters γ (originalNullModelParameters γ p) = p := by
  rcases p with ⟨s,t⟩
  simp [originalNullCartesianParameters, originalNullModelParameters]

def originalNullModelGraph (r B γ : ℝ) (b : OriginalComplexNullParameters → ℂ)
    (p : OriginalRealNullParameters) : ℝ :=
  originalNullModelCenter r B γ p.1 p.2 + originalNullRealRestriction b p

def originalNullCartesianGraph (r B γ : ℝ) (b : OriginalComplexNullParameters → ℂ)
    (p : OriginalRealNullParameters) : ℝ :=
  originalNullModelGraph r B γ b (originalNullCartesianParameters γ p)

def originalNullCartesianDerivative (γ : ℝ) (p : OriginalRealNullParameters) :
    OriginalRealNullParameters →L[ℝ] OriginalRealNullParameters :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ - (γ*p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem originalNullCartesian_hasFDerivAt (γ : ℝ) (p : OriginalRealNullParameters) :
    HasFDerivAt (originalNullCartesianParameters γ) (originalNullCartesianDerivative γ p) p := by
  have hs := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)
  have ht := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)
  have he := (hs.sub ((ht.mul ht).const_mul (γ/2))).prodMk ht
  convert he using 1
  · funext v
    ext <;> simp [originalNullCartesianParameters] <;> ring
  · ext v <;> simp [originalNullCartesianDerivative] <;> ring

theorem originalNullCartesian_realDerivative (γ : ℝ) (g : OriginalRealNullParameters → ℝ)
    (p : OriginalRealNullParameters) (h : DifferentiableAt ℝ g (originalNullCartesianParameters γ p))
    (v : OriginalRealNullParameters) :
    fderiv ℝ (fun q => g (originalNullCartesianParameters γ q)) p v =
      fderiv ℝ g (originalNullCartesianParameters γ p) (v.1-γ*p.2*v.2,v.2) := by
  have h' : HasFDerivAt (fun q => g (originalNullCartesianParameters γ q))
      ((fderiv ℝ g (originalNullCartesianParameters γ p)).comp (originalNullCartesianDerivative γ p)) p :=
    h.hasFDerivAt.comp p (originalNullCartesian_hasFDerivAt γ p)
  rw [h'.fderiv]
  simp [originalNullCartesianDerivative, mul_assoc]

theorem originalNullCartesian_slopeDerivative (γ : ℝ) (g : OriginalRealNullParameters → ℝ)
    (p : OriginalRealNullParameters) (h : ContDiffAt ℝ 2 g (originalNullCartesianParameters γ p))
    (d : ℝ) :
    let c := fun q => g (originalNullCartesianParameters γ q)
    let q := originalNullCartesianParameters γ p
    let η := d-γ*p.2
    originalNullRealDt (originalNullRealDt c) p + 2*d*originalNullRealDt (originalNullRealDs c) p +
      d^2*originalNullRealDs (originalNullRealDs c) p =
    originalNullRealDt (originalNullRealDt g) q - γ*originalNullRealDs g q +
      2*η*originalNullRealDt (originalNullRealDs g) q + η^2*originalNullRealDs (originalNullRealDs g) q := by
  dsimp only
  let q := originalNullCartesianParameters γ p
  have qnear := (originalNullCartesian_hasFDerivAt γ p).continuousAt.eventually
    (h.eventually (by simp : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞)))
  have hs : originalNullRealDs (fun w => g (originalNullCartesianParameters γ w)) =ᶠ[𝓝 p]
      (fun w => originalNullRealDs g (originalNullCartesianParameters γ w)) := by
    filter_upwards [qnear] with w hw
    rw [originalNullRealDs, originalNullCartesian_realDerivative γ g w (hw.differentiableAt (by norm_num))]
    simp [originalNullRealDs]
  have ht : originalNullRealDt (fun w => g (originalNullCartesianParameters γ w)) =ᶠ[𝓝 p]
      (fun w => originalNullRealDt g (originalNullCartesianParameters γ w) -
        γ*w.2*originalNullRealDs g (originalNullCartesianParameters γ w)) := by
    filter_upwards [qnear] with w hw
    rw [originalNullRealDt, originalNullCartesian_realDerivative γ g w (hw.differentiableAt (by norm_num))]
    have hv : ((0 : ℝ)-γ*w.2*1, (1 : ℝ)) = (0,1) - (γ*w.2) • (1,0) := by
      ext <;> simp
    rw [hv, map_sub, ContinuousLinearMap.map_smul]
    rfl
  have hD : ContDiffAt ℝ 1 (fderiv ℝ g) q := h.fderiv_right (m := 1) (by norm_num)
  have hsD : DifferentiableAt ℝ (originalNullRealDs g) q :=
    (hD.clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have htD : DifferentiableAt ℝ (originalNullRealDt g) q :=
    (hD.clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hsC := hsD.comp p (originalNullCartesian_hasFDerivAt γ p).differentiableAt
  have htC := htD.comp p (originalNullCartesian_hasFDerivAt γ p).differentiableAt
  have hγD : HasFDerivAt (fun w : OriginalRealNullParameters => γ*w.2)
      (γ • ContinuousLinearMap.snd ℝ ℝ ℝ) p := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul γ
  have hd := (htC.hasFDerivAt.sub (hγD.mul hsC.hasFDerivAt)).fderiv
  have hss : originalNullRealDs (originalNullRealDs (fun w => g (originalNullCartesianParameters γ w))) p =
      originalNullRealDs (originalNullRealDs g) q := by
    rw [originalNullRealDs, hs.fderiv_eq, originalNullCartesian_realDerivative γ _ p hsD]
    simp [originalNullRealDs,q]
  have hst : originalNullRealDt (originalNullRealDs (fun w => g (originalNullCartesianParameters γ w))) p =
      originalNullRealDt (originalNullRealDs g) q - γ*p.2*originalNullRealDs (originalNullRealDs g) q := by
    rw [originalNullRealDt, hs.fderiv_eq, originalNullCartesian_realDerivative γ _ p hsD]
    have hv : ((0 : ℝ)-γ*p.2*1, (1 : ℝ)) = (0,1) - (γ*p.2) • (1,0) := by ext <;> simp
    rw [hv, map_sub, ContinuousLinearMap.map_smul]
    rfl
  have hsymm : originalNullRealDs (originalNullRealDt g) q = originalNullRealDt (originalNullRealDs g) q := by
    have h₁ := (ContinuousLinearMap.apply ℝ ℝ ((0,1) : OriginalRealNullParameters)).hasFDerivAt.comp q
      (hD.differentiableAt (by norm_num)).hasFDerivAt
    have h₂ := (ContinuousLinearMap.apply ℝ ℝ ((1,0) : OriginalRealNullParameters)).hasFDerivAt.comp q
      (hD.differentiableAt (by norm_num)).hasFDerivAt
    change HasFDerivAt (originalNullRealDt g) _ q at h₁
    change HasFDerivAt (originalNullRealDs g) _ q at h₂
    change (fderiv ℝ (originalNullRealDt g) q) (1,0) = (fderiv ℝ (originalNullRealDs g) q) (0,1)
    rw [h₁.fderiv, h₂.fderiv]
    exact (h.isSymmSndFDerivAt (by norm_num)).eq (1,0) (0,1)
  rw [hss, hst, originalNullRealDt, ht.fderiv_eq]
  change fderiv ℝ (fun w => originalNullRealDt g (originalNullCartesianParameters γ w) -
    γ*w.2*originalNullRealDs g (originalNullCartesianParameters γ w)) p = _ at hd
  rw [hd]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, mul_one, Function.comp_def]
  rw [show (ContinuousLinearMap.snd ℝ ℝ ℝ) (0,1) = 1 from rfl, mul_one]
  rw [originalNullCartesian_realDerivative γ _ p htD, originalNullCartesian_realDerivative γ _ p hsD]
  have hv : ((0 : ℝ)-γ*p.2*1, (1 : ℝ)) = (0,1) - (γ*p.2) • (1,0) := by ext <;> simp
  rw [hv, map_sub, map_sub, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul]
  simp only [smul_eq_mul]
  change originalNullRealDt (originalNullRealDt g) q - γ*p.2*originalNullRealDs (originalNullRealDt g) q -
    (γ*p.2*(originalNullRealDt (originalNullRealDs g) q - γ*p.2*originalNullRealDs (originalNullRealDs g) q) +
      originalNullRealDs g q*γ) +
      2*d*(originalNullRealDt (originalNullRealDs g) q - γ*p.2*originalNullRealDs (originalNullRealDs g) q) +
      d^2*originalNullRealDs (originalNullRealDs g) q = _
  rw [hsymm]
  ring

end PaperI
