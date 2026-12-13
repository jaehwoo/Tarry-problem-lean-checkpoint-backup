import PaperILean.Nov18CollarTransport

noncomputable section
namespace PaperI.CollarScalar
open Filter Set CollarNet CommonNullAssignment ParabolicCollar Preparation
open scoped ContDiff Topology
private abbrev Plane := CollarPlane

private def physicalSeed (γ : ℝ → Plane) (d v : Plane → ℝ) : Seed :=
  ⟨fun s => (γ s).1,fun s => (γ s).2,d ∘ γ,v ∘ γ⟩

private theorem recentered_jac (γ : ℝ → Plane) (d v : Plane → ℝ) (q x : Plane)
    (hγ : DifferentiableAt ℝ γ (q.1+x.1))
    (hd : DifferentiableAt ℝ (d ∘ γ) (q.1+x.1)) (hv : DifferentiableAt ℝ (v ∘ γ) (q.1+x.1)) :
    (centeredSeedAt γ d v q).jac x = (physicalSeed γ d v).jac (q+x) := by
  let S := physicalSeed γ d v
  let d₀ := d (parabolicEval γ d v q)
  let sh := fun z : ℝ => q.1+z
  have hsh : HasDerivAt sh 1 x.1 := (hasDerivAt_id' x.1).const_add q.1
  have lift {f : ℝ→ℝ} (hf : DifferentiableAt ℝ f (q.1+x.1)) :
      HasDerivAt (fun u => f (q.1+u)) (deriv f (q.1+x.1)) x.1 := by
    simpa only [sh,Function.comp_def,mul_one] using hf.hasDerivAt.comp x.1 hsh
  have ha := lift (f:=S.a) hγ.fst
  have hb := lift (f:=S.b) hγ.snd
  have hD := lift (f:=S.d) hd
  have hV := lift (f:=S.v) hv
  have hA := ((((ha.add (hD.mul_const q.2)).add ((hV.mul_const (q.2^2)).div_const 2)).sub
    (hb.const_mul d₀)).sub_const (S.a q.1+S.d q.1*q.2+S.v q.1*q.2^2/2-d₀*S.b q.1)).deriv
  have hB := (hb.sub_const (S.b q.1)).deriv
  have hDD := ((hD.add (hV.mul_const q.2)).sub_const d₀).deriv
  have hVV := hV.deriv
  change deriv (centeredCollarA S.a S.b S.d S.v q.1 q.2 d₀) x.1 -
    centeredCollarD S.d S.v q.1 q.2 d₀ x.1 * deriv (centeredCollarB S.b q.1) x.1 +
    (deriv (centeredCollarD S.d S.v q.1 q.2 d₀) x.1 - centeredCollarV S.v q.1 x.1 *
      deriv (centeredCollarB S.b q.1) x.1)*x.2 + deriv (centeredCollarV S.v q.1) x.1*x.2^2/2 =
    S.jac (q+x)
  change deriv (centeredCollarA S.a S.b S.d S.v q.1 q.2 d₀) x.1 = _ at hA
  change deriv (centeredCollarB S.b q.1) x.1 = _ at hB
  change deriv (centeredCollarD S.d S.v q.1 q.2 d₀) x.1 = _ at hDD
  change deriv (centeredCollarV S.v q.1) x.1 = _ at hVV
  rw [hA,hB,hDD,hVV]
  dsimp only [centeredCollarD,centeredCollarV]
  dsimp only [Seed.jac,Prod.fst_add,Prod.snd_add]
  ring

private theorem original_map_jac (γ : ℝ → Plane) (d v : Plane → ℝ) (q : Plane)
    (hγ : DifferentiableAt ℝ γ q.1) (hd : DifferentiableAt ℝ (d ∘ γ) q.1)
    (hv : DifferentiableAt ℝ (v ∘ γ) q.1) :
    (fderiv ℝ (collarMap γ d v) ![q.1,q.2]).det=(physicalSeed γ d v).jac q := by
  have h := hasFDerivAt_collar (x:=![q.1,q.2]) hγ.fst.hasDerivAt hγ.snd.hasDerivAt hd.hasDerivAt hv.hasDerivAt
  rw [h.fderiv,matrixMap_det,Matrix.det_fin_two]
  simp [collarJac,physicalSeed,Seed.jac]
  ring

private theorem source_jac_smooth {N : ℕ} {γ : ℝ → Plane} {d v : Plane → ℝ} {q : Plane}
    (hγ : ContDiffAt ℝ ∞ γ q.1) (hd : ContDiffAt ℝ ∞ (d ∘ γ) q.1)
    (hv : ContDiffAt ℝ ∞ (v ∘ γ) q.1) : ContDiffAt ℝ N (physicalSeed γ d v).jac q := by
  have lift (f : ℝ→ℝ) (h : ContDiffAt ℝ ∞ f q.1) :
      ContDiffAt ℝ N (fun x : Plane => f x.1) q :=
    (h.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl N)).comp q contDiffAt_fst
  have drv (f : ℝ→ℝ) (h : ContDiffAt ℝ ∞ f q.1) : ContDiffAt ℝ ∞ (deriv f) q.1 := by
    have hh := h.fderiv_right (m:=∞) (by simp)
    exact hh.clm_apply contDiffAt_const
  have hA := lift _ (drv _ hγ.fst)
  have hB := lift _ (drv _ hγ.snd)
  have hD := lift _ (drv _ hd)
  have hV := lift _ (drv _ hv)
  exact ((hA.sub ((lift _ hd).mul hB)).add ((hD.sub ((lift _ hv).mul hB)).mul contDiffAt_snd)).add
    ((hV.mul (contDiffAt_snd.pow 2)).div_const 2)

private theorem near_origin_jac {a b w : ℝ} {γ : ℝ → Plane} {d v : Plane → ℝ}
    {det : Coordinates → ℝ} {q : Plane}
    (hq : q∈Ioo a b ×ˢ Ioo (-w) w)
    (hγ : ContDiffOn ℝ ∞ γ (Ioo a b)) (hd : ContDiffOn ℝ ∞ (d ∘ γ) (Ioo a b))
    (hv : ContDiffOn ℝ ∞ (v ∘ γ) (Ioo a b))
    (hj : ∀ z∈fluxRectangle a b w,det z=(fderiv ℝ (collarMap γ d v) z).det) :
    let S := centeredSeedAt γ d v q
    let g := fun y : Plane => det ![y.1,y.2]
    S.jac =ᶠ[𝓝 0] (fun x => g (q+x)) ∧
      g =ᶠ[𝓝 q] (physicalSeed γ d v).jac := by
  have hh (y : Plane) (hy : y∈Ioo a b ×ˢ Ioo (-w) w) :
      DifferentiableAt ℝ γ y.1 ∧ DifferentiableAt ℝ (d ∘ γ) y.1 ∧ DifferentiableAt ℝ (v ∘ γ) y.1 := by
    have hs := isOpen_Ioo.mem_nhds hy.1
    exact ⟨(hγ.contDiffAt hs).differentiableAt (by simp),(hd.contDiffAt hs).differentiableAt (by simp),
      (hv.contDiffAt hs).differentiableAt (by simp)⟩
  have hp (y : Plane) (hy : y∈Ioo a b ×ˢ Ioo (-w) w) :
      det ![y.1,y.2]=(physicalSeed γ d v).jac y := by
    obtain ⟨ha,hb,hc⟩ := hh y hy
    exact (hj _ hy).trans (original_map_jac γ d v y ha hb hc)
  have hq' := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hq
  have he : ∀ᶠ x : Plane in 𝓝 0, q+x∈Ioo a b ×ˢ Ioo (-w) w := by
    have ht : Tendsto (fun x : Plane => q+x) (𝓝 0) (𝓝 q) := by
      simpa using (continuous_const.add continuous_id).continuousAt (x:= (0:Plane)) |>.tendsto (f:=fun x : Plane => q+x)
    exact ht hq'
  constructor
  · filter_upwards [he] with x hx
    obtain ⟨ha,hb,hc⟩ := hh (q+x) hx
    exact (recentered_jac γ d v q x ha hb hc).trans (hp _ hx).symm
  · filter_upwards [hq'] with y hy
    exact hp y hy


/-- At an original good endpoint the normalized Jacobian is the translated
true determinant as a germ. Every supplied mixed inverse-Jacobian derivative
therefore gives a weighted inverse-Jacobian axis readout of the centered seed. -/
theorem same_good_reciprocal {ι : Type} [DecidableEq ι] {k N e es rate ss sd : ℕ}
    {F : CoefficientSpace k} {P Λ δ U B : ℝ} {E : Set Plane} {c d v : Plane → ℝ}
    {retain : Plane → Prop} {labels : Finset ι} {rep : ι → Plane} {fixed : ι → Fin 6 → ℝ}
    {route : CertificateRoute} {tag : ℝ × ℝ}
    (Q : OriginalParabolicBandResult F P Λ δ U B N e es rate ss sd E c d v
      retain labels rep fixed route tag)
    {q : Plane} (hq : q∈Q.certificate.certificate.prepared.goodParam)
    (hP : 2≤P) (hsmall : P^es*δ≤1/4)
    (hγ : ContDiffOn ℝ ∞ Q.γ (Ioo Q.a Q.b)) (hd : ContDiffOn ℝ ∞ (d ∘ Q.γ) (Ioo Q.a Q.b))
    (hv : ContDiffOn ℝ ∞ (v ∘ Q.γ) (Ioo Q.a Q.b)) :
    let S := centeredSeedAt Q.γ d v q
    S.jac =ᶠ[𝓝 0] (fun x => Q.det ![(q+x).1,(q+x).2]) ∧
      (1/2:ℝ)≤S.jac 0 ∧ S.jac 0≤P^(es+1) ∧
      boundedWidth N (fun x => (S.jac x)⁻¹) Q.scale.L (P^es) := by
  let S := centeredSeedAt Q.γ d v q
  let g := fun y : Plane => Q.det ![y.1,y.2]
  have hg := Q.centered q hq
  have he : |S.jac 0-1| ≤ 1/2 := by
    have hA : |deriv S.a 0-1|≤P^es*δ := hg.linear.1
    have hB : |deriv S.b 0|≤1 := hg.linear.2.1
    have hD : |S.d 0|≤P^es*δ := hg.linear.2.2.1
    rw [show S.jac 0-1=(deriv S.a 0-1)-S.d 0*deriv S.b 0 by simp [Seed.jac]; ring]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    linarith [mul_le_of_le_one_right (abs_nonneg (S.d 0)) hB]
  have hL : 1/2≤S.jac 0 := by linarith [(abs_le.mp he).1]
  have hU : S.jac 0≤P^(es+1) := by
    have hPe := one_le_pow₀ (by linarith : (1:ℝ)≤P) (n:=es)
    rw [pow_succ]
    linarith [(abs_le.mp he).2,le_mul_of_one_le_left (by linarith : 0≤P) hPe]
  have hR : q∈Ioo Q.a Q.b ×ˢ Ioo (-Q.w) Q.w := Q.certificate.germ.base.contained
    (Q.certificate.same_good ▸ hq)
  obtain ⟨hJ,hgJ⟩ := near_origin_jac hR hγ hd hv Q.jacobian_exact
  have hgq : g q≠0 := by
    have hq' : S.jac 0=g q := by simpa only [add_zero] using hJ.self_of_nhds
    rw [← hq']
    linarith
  have hreg : ContDiffAt ℝ N g q :=
    (source_jac_smooth (hγ.contDiffAt (isOpen_Ioo.mem_nhds hR.1)) (hd.contDiffAt (isOpen_Ioo.mem_nhds hR.1))
      (hv.contDiffAt (isOpen_Ioo.mem_nhds hR.1))).congr_of_eventuallyEq hgJ
  have hwidth := centered_bounded_axes (g:=fun y => (g y)⁻¹) (q:=q) (L:=Q.scale.L) (A:=P^es)
    (hreg.inv hgq) (fun i j hij => (le_div_iff₀ (pow_pos (zero_lt_one.trans_le Q.scale.L_one) i)).mp
      (hg.inverse i j hij))
  refine ⟨hJ,hL,hU,?_⟩
  intro i hi word
  have heq : (fun x => (S.jac x)⁻¹) =ᶠ[𝓝 (0:Plane)] (fun x => (g (q+x))⁻¹) := hJ.fun_comp Inv.inv
  change |axisJet (fun x => (S.jac x)⁻¹) i word| * Q.scale.L^(horizontalCount word) ≤ P^es
  rw [axisJet_eventuallyEq heq i word]
  exact hwidth i hi word

end PaperI.CollarScalar
