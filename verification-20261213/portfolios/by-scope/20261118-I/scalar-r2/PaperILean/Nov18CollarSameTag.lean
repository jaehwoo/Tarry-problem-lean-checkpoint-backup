import PaperILean.Nov18CollarNative

noncomputable section
namespace PaperI.CollarScalar
open CollarVolume CollarNet CommonNullAssignment WideRibbon StrongAtlas StrongAtlasActualConstantColumn NullSlice
open Preparation ParabolicCollar Filter Set
open scoped Topology ContDiff

abbrev actualScalarAt {k : ℕ} (F : CoefficientSpace k) (c : CollarPlane → ℝ)
    (g : Fin 6 → ℝ) (n : ℕ) : CollarPlane → ℝ :=
  graphRestriction (originalUpperCoefficientPullback F g)
    (originalGaussGraphPullback g (tangentGraph c)) n ∘ tangentOfPlane

theorem actual_same_tag_retained {ι : Type} [DecidableEq ι] {k N e es rate ss sd : ℕ}
    {F : CoefficientSpace k} {P Λ δ U B Cnet : ℝ} {E : Set CollarPlane} {c d v : CollarPlane → ℝ}
    {retain : CollarPlane → Prop} {labels : Finset ι} {rep : ι → CollarPlane} {fixed : ι → Fin 6 → ℝ}
    {route : CertificateRoute} {tag : ℝ × ℝ}
    (Q : OriginalParabolicBandResult F P Λ δ U B N e es rate ss sd E c d v
      retain labels rep fixed route tag) {q : CollarPlane} (hq : q∈Q.certificate.certificate.prepared.goodParam)
    (hN : 2*k≤N) (hC : 0≤Q.C) (hU : 0≤U) (g : Fin 6 → ℝ)
    (hx : g 2=c (parabolicEval Q.γ d v q)) (hd : g 3=d (parabolicEval Q.γ d v q))
    (hy : g 4=(parabolicEval Q.γ d v q).1) (hz : g 5=(parabolicEval Q.γ d v q).2)
    (hSm : ∃ Ω : Set CollarPlane, IsOpen Ω ∧ q∈Ω ∧ ∀ t, ContDiffOn ℝ ∞
      (nullScalarRoster F c (nullNormalScalar F c 0 (Q.γ Q.referenceClock)) t ∘
        parabolicEval Q.γ d v) Ω)
    (hnorm : ∀ n≤k, ContDiffAt ℝ (2*k:ℕ) (actualScalarAt F c g n) 0)
    (T : Seed)
    (hNet : ∀ (f : CollarPlane→ℝ) (A : ℝ), 0≤A → ContDiffAt ℝ (2*k:ℕ) f 0 →
      (boundedWidth (2*k) (f ∘ (centeredSeedAt Q.γ d v q).map) Q.scale.L A →
        retainedBoundedWidth k (f ∘ T.map) Q.scale.L (Cnet*A)) ∧
      (criticalWidth (2*k) (f ∘ (centeredSeedAt Q.γ d v q).map) Q.scale.L A →
        retainedCriticalWidth k (f ∘ T.map) Q.scale.L (Cnet*A))) :
    let A := (Q.C*parameterLoss N Q.scale.L (Q.b-Q.a) (2*Q.w))*
      ((4+nullOriginalNormalBudget k)*U)
    (∀ n, 0 < n → n≤k → retainedBoundedWidth k (actualScalarAt F c g n ∘ T.map) Q.scale.L (Cnet*A)) ∧
      retainedCriticalWidth k (actualScalarAt F c g 0 ∘ T.map) Q.scale.L (Cnet*A) := by
  intro A
  obtain ⟨Ω,ho,hm,hs⟩ := hSm
  let f := nullScalarRoster F c (nullNormalScalar F c 0 (Q.γ Q.referenceClock))
  let V := parabolicEval Q.γ d v
  let K := Q.C*parameterLoss N Q.scale.L (Q.b-Q.a) (2*Q.w)
  have hK : 0 ≤ K := by dsimp [K,parameterLoss]; positivity
  have hb := nullOriginalNormalBudget_pos k
  have hA : 0 ≤ A := by dsimp [A]; change 0≤K*((4+nullOriginalNormalBudget k)*U); positivity
  have hNormal : K*(nullOriginalNormalBudget k*U) ≤ A :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hU) hK
  have hFour : K*(4*U) ≤ A := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by linarith) hU) hK
  have hTwo : K*(2*U) ≤ A := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by linarith) hU) hK
  obtain ⟨hn,hp,hmix⟩ := same_good_physical_scalar Q hq hC hU ⟨Ω,ho,hm,hs (.inr 0)⟩
  have hF (t) : ContDiffAt ℝ (2*k:ℕ) (f t ∘ V) q :=
    contDiffAt_infty.mp ((hs t).contDiffAt (ho.mem_nhds hm)) _
  constructor
  · intro n hn₀ hnk
    let z : Fin k := ⟨n-1,by omega⟩
    have hz' : z.val+1=n := by dsimp [z]; omega
    apply (hNet (actualScalarAt F c g n) A hA (hnorm n hnk)).1
    rw [show actualScalarAt F c g n ∘ (centeredSeedAt Q.γ d v q).map =
      (fun x => (f (.inl z) ∘ V) (q+x)) by
      rw [original_scalar_centered F c Q.γ d v q g hx hd hy hz n]
      simp [f,V,nullScalarRoster,hz',show n≠0 by omega]]
    exact centered_bounded_axes (hF (.inl z))
      (fun i j hij => (hn z i j (hij.trans hN)).trans hNormal)
  · apply (hNet (actualScalarAt F c g 0) A hA (hnorm 0 (by omega))).2
    let f₀ := f (.inr 0) ∘ V
    have he : actualScalarAt F c g 0 ∘ (centeredSeedAt Q.γ d v q).map =
        fun x => f₀ (q+x)-f₀ q := by
      rw [original_scalar_centered F c Q.γ d v q g hx hd hy hz 0]
      funext x
      simp [f₀,f,V,nullScalarRoster]
    rw [he]
    exact centered_critical_axes (f₀ q) (hF (.inr 0))
      (fun i hip hi => (hp i hip (hi.trans hN)).trans hFour)
      (fun i j hi => (hmix i j (hi.trans hN)).trans hTwo)

end PaperI.CollarScalar
