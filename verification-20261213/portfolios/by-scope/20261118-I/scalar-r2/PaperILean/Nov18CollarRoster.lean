import PaperILean.Nov18CollarTaylorRows

noncomputable section
namespace PaperI.CollarScalar
open CollarVolume CollarNet CommonNullAssignment WideRibbon StrongAtlas StrongAtlasActualConstantColumn
open Preparation ParabolicCollar Set
open scoped ContDiff

private theorem eval_regular {γ : ℝ → CollarPlane} {d v : CollarPlane → ℝ} {a b : ℝ}
    (hγ : ContDiffOn ℝ ∞ γ (Ioo a b)) (hd : ContDiffOn ℝ ∞ (d ∘ γ) (Ioo a b))
    (hv : ContDiffOn ℝ ∞ (v ∘ γ) (Ioo a b)) (q : CollarPlane) (hq : q.1∈Ioo a b) :
    ContDiffAt ℝ ∞ (parabolicEval γ d v) q := by
  have hγ' := (hγ.contDiffAt (isOpen_Ioo.mem_nhds hq)).comp q contDiffAt_fst
  have hd' := (hd.contDiffAt (isOpen_Ioo.mem_nhds hq)).comp q contDiffAt_fst
  have hv' := (hv.contDiffAt (isOpen_Ioo.mem_nhds hq)).comp q contDiffAt_fst
  change ContDiffAt ℝ ∞ (fun x : CollarPlane =>
    ((γ x.1).1+(d ∘ γ) x.1*x.2+(v ∘ γ) x.1*x.2^2/2,(γ x.1).2+x.2)) q
  exact ((hγ'.fst.add (hd'.mul contDiffAt_snd)).add ((hv'.mul (contDiffAt_snd.pow 2)).div_const 2)).prodMk
    (hγ'.snd.add contDiffAt_snd)

theorem original_seed_smooth {γ : ℝ → CollarPlane} {d v : CollarPlane → ℝ} {a b : ℝ}
    (hγ : ContDiffOn ℝ ∞ γ (Ioo a b)) (hd : ContDiffOn ℝ ∞ (d ∘ γ) (Ioo a b))
    (hv : ContDiffOn ℝ ∞ (v ∘ γ) (Ioo a b)) (q : CollarPlane) (hq : q.1∈Ioo a b) (N : ℕ) :
    (centeredSeedAt γ d v q).Smooth N := by
  have htime : ContDiffAt ℝ ∞ (fun x : ℝ => q.1+x) 0 := contDiffAt_const.add contDiffAt_id
  have shift {f : ℝ → ℝ} (h : ContDiffAt ℝ ∞ f q.1) :
      ContDiffAt ℝ (N:ℕ) (fun x : ℝ => f (q.1+x)) 0 :=
    contDiffAt_infty.mp ((show ContDiffAt ℝ ∞ f (q.1+0) by simpa using h).comp 0 htime) N
  have ha := shift (hγ.contDiffAt (isOpen_Ioo.mem_nhds hq)).fst
  have hb := shift (hγ.contDiffAt (isOpen_Ioo.mem_nhds hq)).snd
  have hd' := shift (hd.contDiffAt (isOpen_Ioo.mem_nhds hq))
  have hv' := shift (hv.contDiffAt (isOpen_Ioo.mem_nhds hq))
  exact ⟨((((ha.add (hd'.mul contDiffAt_const)).add ((hv'.mul contDiffAt_const).div_const 2)).sub
    (contDiffAt_const.mul hb)).sub contDiffAt_const),hb.sub contDiffAt_const,
    (hd'.add (hv'.mul contDiffAt_const)).sub contDiffAt_const,hv'⟩

theorem assigned_collar_scalar_rows {ι : Type} [DecidableEq ι] {k N e es rate ss sd : ℕ}
    {F : CoefficientSpace k} {P Λ δ U B Cnet : ℝ} {E : Set CollarPlane} {c d v : CollarPlane → ℝ}
    {retain : CollarPlane → Prop} {labels : Finset ι} {rep : ι → CollarPlane} {fixed : ι → Fin 6 → ℝ}
    {route : CertificateRoute} {tag : ℝ × ℝ}
    (Q : OriginalParabolicBandResult F P Λ δ U B N e es rate ss sd E c d v
      retain labels rep fixed route tag) {q : CollarPlane} (hq : q∈Q.certificate.certificate.prepared.goodParam)
    (hN : 2*k≤N) (hC : 0≤Q.C) (hU : 0≤U) (hNetCost : 0≤Cnet) (g : Fin 6 → ℝ)
    (hx : g 2=c (parabolicEval Q.γ d v q)) (hd : g 3=d (parabolicEval Q.γ d v q))
    (hy : g 4=(parabolicEval Q.γ d v q).1) (hz : g 5=(parabolicEval Q.γ d v q).2)
    (hE : IsOpen E) (hc : ContDiffOn ℝ ∞ c E) (hγ : ContDiffOn ℝ ∞ Q.γ (Ioo Q.a Q.b))
    (hDs : ContDiffOn ℝ ∞ (d ∘ Q.γ) (Ioo Q.a Q.b)) (hVs : ContDiffOn ℝ ∞ (v ∘ Q.γ) (Ioo Q.a Q.b))
    (T : Seed) (hT : T.Smooth (2*k)) (hT₀ : T.Centered)
    (hNet : ∀ (f : CollarPlane→ℝ) (A : ℝ), 0≤A → ContDiffAt ℝ (2*k:ℕ) f 0 →
      (boundedWidth (2*k) (f ∘ (centeredSeedAt Q.γ d v q).map) Q.scale.L A →
        retainedBoundedWidth k (f ∘ T.map) Q.scale.L (Cnet*A)) ∧
      (criticalWidth (2*k) (f ∘ (centeredSeedAt Q.γ d v q).map) Q.scale.L A →
        retainedCriticalWidth k (f ∘ T.map) Q.scale.L (Cnet*A))) :
    ScalarTaylorBounds (originalUpperCoefficientPullback F g)
      (originalGaussGraphPullback g (tangentGraph c)) T Q.scale.L
      (Cnet*((Q.C*parameterLoss N Q.scale.L (Q.b-Q.a) (2*Q.w))*((4+nullOriginalNormalBudget k)*U))) := by
  let Ω := Ioo Q.a Q.b ×ˢ Ioo (-Q.w) Q.w
  let V := parabolicEval Q.γ d v
  let G := originalGaussGraphPullback g (tangentGraph c)
  have ho : IsOpen Ω := isOpen_Ioo.prod isOpen_Ioo
  have hqΩ := Q.certificate.germ.base.contained (Q.certificate.same_good ▸ hq)
  have hMaps : MapsTo V Ω E := by
    intro x hxΩ
    apply Q.certificate.certificate.prepared.inside
    rw [Q.certificate.patch_eq]
    rcases Q.actual_route with ⟨z,_,hSeed,hPatch⟩ | ⟨_,hPatch⟩
    · rw [hPatch]
      exact ⟨![x.1,x.2],hxΩ,(congrArg (fun u => parabolicEval u d v x) hSeed).symm⟩
    · rw [hPatch]
      exact ⟨![x.1,x.2],hxΩ,rfl⟩
  have hVE : ContDiffOn ℝ ∞ V Ω :=
    fun x hxΩ => (eval_regular hγ hDs hVs x hxΩ.1).contDiffWithinAt
  have hSm := nullScalarRoster_contDiffOn F hE hc (nullNormalScalar F c 0 (Q.γ Q.referenceClock))
  have hBase : originalGaussGraphBaseChange g 0 = tangentOfPlane (V q) := by
    rw [tangentOfPlane_apply]
    ext i; fin_cases i <;> simp [originalGaussGraphBaseChange,hy,hz,V]
  have hcT : ContDiffAt ℝ (2*k:ℕ) (tangentGraph c) (tangentOfPlane (V q)) := by
    have hpc : ContDiffAt ℝ (2*k:ℕ) c (V q) :=
      contDiffAt_infty.mp (hc.contDiffAt (hE.mem_nhds (hMaps hqΩ))) _
    have hb : planeIn (tangentOfPlane (V q))=V q := by
      change ((tangentOfPlane (V q)) 0,(tangentOfPlane (V q)) 1)=V q
      simp
    change ContDiffAt ℝ (2*k:ℕ) (c ∘ planeIn) (tangentOfPlane (V q))
    exact (show ContDiffAt ℝ (2*k:ℕ) c (planeIn (tangentOfPlane (V q))) by rwa [hb]).comp
      (tangentOfPlane (V q)) planeIn.contDiff.contDiffAt
  have hG : ContDiffAt ℝ (2*k:ℕ) G 0 :=
    originalGaussGraphPullback_contDiffAt g (tangentGraph c) 0 _ (hBase.symm ▸ hcT)
  have hG0 : G 0=0 := by simp [G,originalGaussGraphPullback,hBase,tangentGraph,hx,V]
  have hNorm (n : ℕ) (_ : n≤k) : ContDiffAt ℝ (2*k:ℕ) (actualScalarAt F c g n) 0 := by
    have hs := graphRestriction_contDiffAt (originalUpperCoefficientPullback F g) n hG
    have hh : ContDiffAt ℝ (2*k:ℕ) (graphRestriction (originalUpperCoefficientPullback F g) G n)
        (tangentOfPlane 0) := by simpa only [map_zero] using hs
    exact hh.comp 0 tangentOfPlane.contDiff.contDiffAt
  obtain ⟨hb,hp⟩ := actual_same_tag_retained Q hq hN hC hU g hx hd hy hz
    ⟨Ω,ho,hqΩ,fun t => (hSm t).comp hVE hMaps⟩ hNorm T hNet
  have hBudget := nullOriginalNormalBudget_pos k
  apply scalar_taylor_of_retained _ _ hG hG0 hT hT₀ Q.scale.L_one _ hb hp
  unfold parameterLoss
  positivity

end PaperI.CollarScalar
