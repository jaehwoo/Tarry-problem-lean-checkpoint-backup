import PaperILean.Nov18CollarScalar
import PaperILean.PaperIIOrdinaryScalarWidths

/-! Relative bounds read from the original physical roster at the indexed good point. -/

noncomputable section
namespace PaperI.CollarScalar
open Set Filter CommonNullAssignment CollarNet WideRibbon Preparation ParabolicCollar
open scoped ContDiff Topology

private abbrev Plane := CollarPlane
private def evaluateCLM (v : Plane) : (Plane →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.apply ℝ ℝ v

private theorem derivX_read (f : Plane → ℝ) (q : Plane) (hf : DifferentiableAt ℝ f q) :
    derivX f q = fderiv ℝ f q (1,0) := by
  have h : HasDerivAt (fun x : ℝ => (x,q.2)) ((1,0) : Plane) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  exact (hf.hasFDerivAt.comp_hasDerivAt q.1 h).deriv

private theorem derivY_read (f : Plane → ℝ) (q : Plane) (hf : DifferentiableAt ℝ f q) :
    derivY f q = fderiv ℝ f q (0,1) := by
  have h : HasDerivAt (fun y : ℝ => (q.1,y)) ((0,1) : Plane) q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
  exact (hf.hasFDerivAt.comp_hasDerivAt q.2 h).deriv

private theorem derivX_eventuallyEq {f g : Plane → ℝ} {q : Plane}
    (h : f =ᶠ[𝓝 q] g) : derivX f q = derivX g q := by
  exact (h.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt.tendsto).deriv_eq

private theorem derivY_eventuallyEq {f g : Plane → ℝ} {q : Plane}
    (h : f =ᶠ[𝓝 q] g) : derivY f q = derivY g q := by
  exact (h.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt.tendsto).deriv_eq

private theorem evalCLM_comp_at (f : Plane → ℝ) (q v : Plane)
    (hf : DifferentiableAt ℝ (fderiv ℝ f) q) :
    HasFDerivAt (fun r => fderiv ℝ f r v)
      ((evaluateCLM v).comp (fderiv ℝ (fderiv ℝ f) q)) q :=
  (evaluateCLM v).hasFDerivAt.comp q hf.hasFDerivAt

private theorem second_partials_commute {f : Plane → ℝ} {U : Set Plane}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (q : Plane) (hq : q ∈ U) :
    derivX (derivY f) q = derivY (derivX f) q := by
  have hsm : ContDiffAt ℝ ∞ f q := hf.contDiffAt (hU.mem_nhds hq)
  have hff : DifferentiableAt ℝ (fderiv ℝ f) q :=
    (hsm.fderiv_right (m := 1) (by exact mod_cast (show (1 : WithTop ℕ∞) + 1 ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) from by norm_cast))).differentiableAt le_rfl
  have hdiff (v : Plane) : HasFDerivAt (fun r => fderiv ℝ f r v)
      ((evaluateCLM v).comp (fderiv ℝ (fderiv ℝ f) q)) q := evalCLM_comp_at f q v hff
  have hY : derivY f =ᶠ[𝓝 q] fun r => fderiv ℝ f r (0,1) := by
    filter_upwards [hU.mem_nhds hq] with r hr
    exact derivY_read f r ((hf.contDiffAt (hU.mem_nhds hr)).differentiableAt (by simp))
  have hX : derivX f =ᶠ[𝓝 q] fun r => fderiv ℝ f r (1,0) := by
    filter_upwards [hU.mem_nhds hq] with r hr
    exact derivX_read f r ((hf.contDiffAt (hU.mem_nhds hr)).differentiableAt (by simp))
  rw [derivX_eventuallyEq hY, derivY_eventuallyEq hX,
    derivX_read _ q (hdiff (0,1)).differentiableAt, derivY_read _ q (hdiff (1,0)).differentiableAt,
    (hdiff (0,1)).fderiv, (hdiff (1,0)).fderiv]
  have hs : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  exact (hsm.isSymmSndFDerivAt hs).eq (1,0) (0,1)

private theorem horizontal_derivY_commute {f : Plane → ℝ} {U : Set Plane}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (a : ℕ) :
    EqOn (horizontalJet (derivY f) a) (derivY (horizontalJet f a)) U := by
  induction a with
  | zero => intro q hq; rfl
  | succ a ih =>
    intro q hq
    rw [horizontalJet_succ, horizontalJet_succ,
      derivX_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U,hU.mem_nhds hq,ih⟩)]
    exact second_partials_commute hU (contDiffOn_horizontalJet hU hf a) q hq

private theorem mixedJet_congr_right {f g : Plane → ℝ} {U : Set Plane}
    (hU : IsOpen U) (he : EqOn f g U) (b : ℕ) : EqOn (derivY^[b] f) (derivY^[b] g) U := by
  induction b with
  | zero => exact he
  | succ b ih =>
    intro q hq
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact derivY_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U,hU.mem_nhds hq,ih⟩)

private theorem mixedJet_prepare {f : Plane → ℝ} {U : Set Plane}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (a b : ℕ) :
    EqOn (mixedJet (derivY f) a b) (mixedJet f a (b+1)) U := by
  unfold mixedJet
  rw [Function.iterate_succ_apply]
  exact mixedJet_congr_right hU (horizontal_derivY_commute hU hf a) b

/-- Ratios of the actual selected parameter dimensions, retained explicitly. -/
def parameterLoss (N : ℕ) (L len width : ℝ) : ℝ :=
  (max 1 (L/len))^N * (max 1 width⁻¹)^N

private theorem rescale {N i j : ℕ} {B L len width x : ℝ}
    (hL : 0 ≤ L) (hl : 0 < len) (hw : 0 < width) (hB : 0 ≤ B)
    (hij : i+j≤N) (h : |x| ≤ B/(len^i*width^j)) :
    |x| * L^i ≤ B*parameterLoss N L len width := by
  have h₁ : (L/len)^i ≤ (max 1 (L/len))^N :=
    (pow_le_pow_left₀ (div_nonneg hL hl.le) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) (by omega))
  have h₂ : (width⁻¹)^j ≤ (max 1 width⁻¹)^N :=
    (pow_le_pow_left₀ (inv_nonneg.mpr hw.le) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) (by omega))
  calc
    _ ≤ (B/(len^i*width^j)) * L^i := mul_le_mul_of_nonneg_right h (pow_nonneg hL _)
    _ = B*((L/len)^i*width⁻¹^j) := by rw [div_pow]; simp [div_eq_mul_inv,mul_inv]; ring
    _ ≤ B*parameterLoss N L len width := mul_le_mul_of_nonneg_left
      (mul_le_mul h₁ h₂ (by positivity) (by positivity)) hB

/-- Parent and bounded normals come from one original certificate. Its actual
domain dimensions and the preparation constant remain visible. -/
theorem same_good_physical_scalar {ι : Type} [DecidableEq ι] {k N e es rate ss sd : ℕ}
    {F : CoefficientSpace k} {P Λ δ U B : ℝ} {E : Set Plane} {c d v : Plane → ℝ}
    {retain : Plane → Prop} {labels : Finset ι} {rep : ι → Plane} {fixed : ι → Fin 6 → ℝ}
    {route : CertificateRoute} {tag : ℝ × ℝ}
    (Q : OriginalParabolicBandResult F P Λ δ U B N e es rate ss sd E c d v
      retain labels rep fixed route tag)
    {q : Plane} (hq : q∈Q.certificate.certificate.prepared.goodParam)
    (hC : 0 ≤ Q.C) (hU : 0 ≤ U)
    (hSm : ∃ Ω : Set Plane, IsOpen Ω ∧ q∈Ω ∧ ContDiffOn ℝ ∞
      ((nullScalarRoster F c (nullNormalScalar F c 0 (Q.γ Q.referenceClock)) (.inr 0)) ∘
        parabolicEval Q.γ d v) Ω) :
    let f := nullScalarRoster F c (nullNormalScalar F c 0 (Q.γ Q.referenceClock))
    let eval := parabolicEval Q.γ d v
    let K := Q.C*parameterLoss N Q.scale.L (Q.b-Q.a) (2*Q.w)
    (∀ t : Fin k, ∀ i j, i+j≤N →
      |mixedJet (f (.inl t) ∘ eval) i j q| * Q.scale.L^i ≤ K*(nullOriginalNormalBudget k*U)) ∧
    (∀ i, 0 < i → i≤N →
      |mixedJet (f (.inr 0) ∘ eval) i 0 q| * Q.scale.L^(i-1) ≤ K*(4*U)) ∧
    ∀ i j, i+(j+1)≤N →
      |mixedJet (f (.inr 0) ∘ eval) i (j+1) q| * Q.scale.L^i ≤ K*(2*U) := by
  intro f eval K
  have hq' : q∈Q.certificate.germ.base.good := Q.certificate.same_good ▸ hq
  have hdom := Q.certificate.germ.base.contained hq'
  have hlen : 0 < Q.b-Q.a := sub_pos.mpr (lt_trans hdom.1.1 hdom.1.2)
  have hw : 0 < 2*Q.w := by linarith [hdom.2.1,hdom.2.2]
  have hL : 0 < Q.scale.L := zero_lt_one.trans_le Q.scale.L_one
  have hb := (Q.certificate.germ.base.bounds q hq').1
  constructor
  · intro t i j hij
    have hx := hb (.inl t) i j hij
    change |mixedJet (f (.inl t) ∘ eval) i j q| ≤
      Q.C*(nullOriginalNormalBudget k*U)/((Q.b-Q.a)^i*(2*Q.w)^j) at hx
    have hBudget := nullOriginalNormalBudget_pos k
    exact (rescale hL.le hlen hw (by positivity) hij hx).trans_eq (by dsimp [K]; ring)
  constructor
  · intro i hip hi
    have hx := hb (.inr 0) i 0 (by omega)
    change |mixedJet (f (.inr 0) ∘ eval) i 0 q| ≤ Q.C*(4*U*Q.scale.L)/_ at hx
    have h := rescale hL.le hlen hw (by positivity) (by omega : i+0≤N) hx
    have hdiv : |mixedJet (f (.inr 0) ∘ eval) i 0 q| * Q.scale.L^(i-1) * Q.scale.L ≤
        K*(4*U)*Q.scale.L := by
      rw [mul_assoc,←pow_succ,show i-1+1=i by omega]
      exact h.trans_eq (by dsimp [K]; ring)
    exact le_of_mul_le_mul_right hdiv hL
  · intro i j hij
    obtain ⟨Ω,hOpen,hmem,hsm⟩ := hSm
    have hx := Q.certificate.germ.derivative q hq' i j (by omega)
    change |mixedJet (derivY (f (.inr 0) ∘ eval)) i j q| ≤ Q.C*(2*U)/_ at hx
    rw [mixedJet_prepare hOpen hsm i j hmem] at hx
    exact (rescale hL.le hlen hw (by positivity) (by omega : i+j≤N) hx).trans_eq (by dsimp [K]; ring)

end PaperI.CollarScalar
