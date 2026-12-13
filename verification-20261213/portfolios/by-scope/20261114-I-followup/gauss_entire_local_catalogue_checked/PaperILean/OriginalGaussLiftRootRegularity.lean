import PaperILean.OriginalGaussTangentialMargins
import PaperILean.OriginalNormalGraphSmooth

/-! A moved lifted point with the two actual normal/Gauss pivots has
an actual smooth normal graph germ, and the rational readouts give its
literal graph frame. -/
noncomputable section
namespace PaperI
open Set Filter
open scoped Topology ContDiff

private theorem gaussHessian_first_column (c : OriginalGaussPlane → ℝ)
    (v u : OriginalGaussPlane) (hc : ContDiffAt ℝ 2 c v) :
    fderiv ℝ (originalGaussCy c) v u = fderiv ℝ (fderiv ℝ c) v u ![1,0] := by
  unfold originalGaussCy
  have hd := ((hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  rw [(hd.clm_apply (hasFDerivAt_const (![1,0] : OriginalGaussPlane) v)).fderiv]
  simp

theorem originalGauss_rational_actual_regular_root {k n : ℕ}
    (F : CoefficientSpace k) (a w : OriginalGaussPlane)
    (hQ : originalGaussParameterEquations F n (a,w) = 0)
    (hκ : originalNormalPhase F (n+1) ![w 0,w 1,a 1] ≠ 0)
    (hR : originalGaussNormalHessian (originalNormalPhase F n) ![w 0,w 1,a 1] ![1,0] ![1,0] ≠ 0) :
    w ∈ originalGaussRegularRootSet F n (a 0) (a 1) ∧
      ∃ c : OriginalGaussPlane → ℝ, c ![w 1,a 1] = w 0 ∧
        ContDiffAt ℝ ∞ c ![w 1,a 1] ∧
        (∀ᶠ v in 𝓝 (![w 1,a 1] : OriginalGaussPlane),
          originalNormalPhase F n (originalNormalLift c v) = 0) ∧
        originalGaussCy c ![w 1,a 1] = a 0 ∧
        originalGaussR c ![w 1,a 1] =
          originalGaussNormalHessian (originalNormalPhase F n) ![w 0,w 1,a 1] ![1,0] ![1,0] := by
  let x : PhysicalSpace := ![w 0,w 1,a 1]
  let v : OriginalGaussPlane := ![w 1,a 1]
  let G := originalNormalPhase F n
  have hQ₀ : G x = 0 := by
    rw [originalGaussParameterEquations_apply] at hQ
    exact congrFun hQ 0
  have hQ₁ : fderiv ℝ G x ![0,1,0]+a 0*fderiv ℝ G x ![1,0,0]=0 := by
    rw [originalGaussParameterEquations_apply] at hQ
    exact congrFun hQ 1
  have hG : ContDiffAt ℝ ∞ G x := (originalNormalPhase_contDiff F n _).contDiffAt
  have hκ' : fderiv ℝ G x ![1,0,0] ≠ 0 := by
    change fderiv ℝ (originalNormalPhase F n) x ![1,0,0] ≠ 0
    rwa [originalNormalPhase_dx]
  obtain ⟨c,hcval,hc,hroot,_⟩ :=
    originalNormal_local_graph_of_order G (w 0) v ∞ (by simp) hG hQ₀ hκ'
  have hx : originalNormalLift c v = x := by
    unfold originalNormalLift
    rw [hcval]
    rfl
  have hgrad : originalGaussNormalGradient G x ![1,0] = originalGaussCy c v := by
    have hg := originalGaussNormalGradient_eq G c v ![1,0]
      (hx.symm ▸ hG.differentiableAt (by simp)) (hc.differentiableAt (by simp)) hroot (hx.symm ▸ hκ')
    rwa [hx] at hg
  have hgradActual : originalGaussNormalGradient G x ![1,0] = a 0 := by
    change -fderiv ℝ G x ![0,1,0] / fderiv ℝ G x ![1,0,0] = a 0
    apply (div_eq_iff hκ').mpr
    linarith only [hQ₁]
  have hcy : originalGaussCy c v = a 0 := hgrad.symm.trans hgradActual
  have hc₂ : ContDiffAt ℝ 2 c v := hc.of_le (by decide)
  have hG₂ : ContDiffAt ℝ 2 G x := hG.of_le (by decide)
  have hr : originalGaussR c v = originalGaussNormalHessian G x ![1,0] ![1,0] := by
    have H := originalGaussNormalHessian_eq G c v ![1,0] ![1,0] (hx.symm ▸ hG₂)
      hc₂ hroot (hx.symm ▸ hκ')
    rw [hx,← gaussHessian_first_column c v ![1,0] hc₂] at H
    exact H.symm
  have hκc : originalNormalPhase F (n+1) ![c v,w 1,a 1] ≠ 0 := by
    rw [hcval]
    exact hκ
  have hRc : originalGaussR c v ≠ 0 := by rwa [hr]
  have hreg := originalNormal_graph_mem_regular_roots F n c (w 1) (a 1) hc₂ hroot hκc hRc
  have he : (![w 0,w 1] : OriginalGaussPlane) = w := by
    ext i
    fin_cases i <;> rfl
  refine ⟨?_,c,hcval,hc,hroot,hcy,hr⟩
  change ![c v,w 1] ∈ originalGaussRegularRootSet F n (originalGaussCy c v) (a 1) at hreg
  simpa only [hcval,hcy,he] using hreg

/-- Transfer regularity on the same branch and read the exact Gauss frame in
the original coordinates. The relative correction is between the actual
frames throughout, including in the presence of large absolute shear. -/
theorem originalGauss_readout_covariance {k n : ℕ} (F : CoefficientSpace k)
    (hn : 1 ≤ n) (g : Fin 6 → ℝ) (a w : OriginalGaussPlane)
    (hQ : originalGaussParameterEquations F n
      (originalGaussParameterTranslate g a,originalGaussRootTransport g a w) = 0)
    (hκ : originalNormalPhase F (n+1)
      (originalUpperAffineEval g ![w 0,w 1,a 1]) ≠ 0)
    (hR : originalGaussNormalHessian (originalNormalPhase (originalUpperCoefficientPullback F g) n)
      ![w 0,w 1,a 1] ![1,0] ![1,0] ≠ 0) :
    let a' := originalGaussParameterTranslate g a
    let w' := originalGaussRootTransport g a w
    let J := originalUpperCoefficientPullback F g
    w' ∈ originalGaussRegularRootSet F n (a' 0) (a' 1) ∧
      originalGaussLiftFrame (n := n) F a' w' =
        originalUpperAffineComp g (originalGaussLiftFrame (n := n) J a w) := by
  intro a' w' J
  have hjQ : originalGaussParameterEquations J n (a,w) = 0 := by
    rw [originalGauss_equations_fixed_frame F hn]
    exact hQ
  have hjκ : originalNormalPhase J (n+1) ![w 0,w 1,a 1] ≠ 0 := by
    rw [originalUpperCoefficientPullback_normal F g (n+1) (by omega)]
    exact hκ
  obtain ⟨_,b,hbval,hb,hbRoot,hbY,hbR⟩ := originalGauss_rational_actual_regular_root J a w hjQ hjκ hR
  let x : PhysicalSpace := ![w' 0,w' 1,a' 1]
  let v : OriginalGaussPlane := ![w' 1,a' 1]
  let t : OriginalGaussPlane := ![w 1,a 1]
  let G := originalNormalPhase F n
  have hzero : G x = 0 := by
    change originalGaussParameterEquations F n (a',w')=0 at hQ
    rw [originalGaussParameterEquations_apply] at hQ
    exact congrFun hQ 0
  have hG : ContDiffAt ℝ ∞ G x := (originalNormalPhase_contDiff F n _).contDiffAt
  have hκ' : fderiv ℝ G x ![1,0,0] ≠ 0 := by
    change fderiv ℝ (originalNormalPhase F n) x ![1,0,0] ≠ 0
    rw [originalNormalPhase_dx]
    exact hκ
  obtain ⟨c,hcval,hc,hcRoot,_⟩ :=
    originalNormal_local_graph_of_order G (w' 0) v ∞ (by simp) hG hzero hκ'
  let b₀ := originalGaussGraphPullback g c
  have hbase : originalGaussGraphBaseChange g t = v := rfl
  have hc₂ : ContDiffAt ℝ 2 c v := hc.of_le (by decide)
  have hb₀ : ContDiffAt ℝ 2 b₀ t := originalGaussGraphPullback_contDiffAt g c t 2 (hbase.symm ▸ hc₂)
  have hb₀val : b₀ t = w 0 := by
    simp only [b₀,originalGaussGraphPullback,hbase,hcval]
    change w 0 + g 0 * w 1 + g 1 * a 1 + g 2 - g 0 * w 1 - g 1 * a 1 - g 2 = w 0
    ring
  have hb₀Root : ∀ᶠ u in 𝓝 t, originalNormalPhase J n (originalNormalLift b₀ u) = 0 := by
    have ht := (originalGaussGraphBaseChange_hasFDerivAt g t).continuousAt
    rw [ContinuousAt,hbase] at ht
    filter_upwards [ht.eventually hcRoot] with u hu
    rw [originalUpperCoefficientPullback_normal F g n hn]
    exact (originalGaussGraphPullback_zero_iff g c G u).2 hu
  have hb₀b : b₀ =ᶠ[𝓝 t] b := by
    have hbaseZ : originalNormalLift b t = (![w 0,w 1,a 1] : PhysicalSpace) := by
      unfold originalNormalLift
      rw [hbval]
      rfl
    have hbG : ContDiffAt ℝ ∞ (originalNormalPhase J n) ![w 0,w 1,a 1] :=
      (originalNormalPhase_contDiff J n _).contDiffAt
    have hbjκ : fderiv ℝ (originalNormalPhase J n) ![w 0,w 1,a 1] ![1,0,0] ≠ 0 := by
      rwa [originalNormalPhase_dx]
    obtain ⟨b₁,hb₁,_,_,huniq⟩ := originalNormal_local_graph_of_order (originalNormalPhase J n)
      (w 0) t ∞ (by simp) hbG (congrFun ((originalGaussParameterEquations_apply J n a w).symm ▸ hjQ) 0) hbjκ
    exact (originalNormal_graph_agrees_with_selected _ _ _ b₁ b₀ huniq hb₀.continuousAt hb₀val hb₀Root).trans
      (originalNormal_graph_agrees_with_selected _ _ _ b₁ b huniq hb.continuousAt hbval hbRoot).symm
  have heR : originalGaussR b₀ t = originalGaussR b t := by
    have heD : originalGaussCy b₀ =ᶠ[𝓝 t] originalGaussCy b := by
      filter_upwards [hb₀b.eventuallyEq_nhds] with q hq
      exact congrArg (fun L : OriginalGaussPlane →L[ℝ] ℝ => L ![1,0]) hq.fderiv_eq
    exact congrArg (fun L : OriginalGaussPlane →L[ℝ] ℝ => L ![1,0]) heD.fderiv_eq
  have hr : originalGaussR c v ≠ 0 := by
    have hcov := originalGaussGraphPullback_R c g t (hbase.symm ▸ hc₂)
    rw [hbase] at hcov
    rw [← hcov,heR,hbR]
    exact hR
  have hr₀ : originalGaussR b₀ t ≠ 0 := heR.symm ▸ (hbR.symm ▸ hR)
  have hp : originalGaussCy c v = a' 0 := by
    have he := originalGaussGraphPullback_Cy c g t (hbase.symm ▸ hc₂.differentiableAt (by norm_num))
    rw [hbase] at he
    have hy : originalGaussCy b₀ t = originalGaussCy b t :=
      congrArg (fun L : OriginalGaussPlane →L[ℝ] ℝ => L ![1,0]) hb₀b.fderiv_eq
    rw [hy,hbY] at he
    change _ = a 0 + g 0
    linarith only [he]
  have hnorm : originalNormalPhase F (n+1) (originalNormalLift c v) ≠ 0 := by
    change originalNormalPhase F (n+1) ![c v,w' 1,a' 1] ≠ 0
    rw [hcval]
    exact hκ
  have hreg := originalNormal_graph_mem_regular_roots F n c (w' 1) (a' 1) hc₂ hcRoot hnorm hr
  change ![c v,w' 1] ∈ originalGaussRegularRootSet F n (originalGaussCy c v) (a' 1) at hreg
  have hvec (u : OriginalGaussPlane) : (![u 0,u 1] : OriginalGaussPlane) = u := by
    ext i
    fin_cases i <;> rfl
  refine ⟨by simpa only [hcval,hp,hvec] using hreg,?_⟩
  let Y := fun _ : OriginalGaussPlane => w' 1
  let Y₀ := fun _ : OriginalGaussPlane => w 1
  have hC := originalGaussLiftFrame_eq (n := n) F c Y a' hc₂ hcRoot hnorm
  have hJ := originalGaussLiftFrame_eq (n := n) J b₀ Y₀ a hb₀ hb₀Root (by
    change originalNormalPhase J (n+1) ![b₀ t,w 1,a 1] ≠ 0
    rw [hb₀val]
    exact hjκ)
  dsimp only [Y,Y₀] at hC hJ
  rw [hcval,hvec] at hC
  rw [hb₀val,hvec] at hJ
  rw [hC,hJ]
  have hZ := originalGaussGraphPullback_Cz c g t (hbase.symm ▸ hc₂.differentiableAt (by norm_num))
  have hS := originalGaussGraphPullback_S c g t (hbase.symm ▸ hc₂)
  have hRR := originalGaussGraphPullback_R c g t (hbase.symm ▸ hc₂)
  rw [hbase] at hZ hS hRR
  have hD : originalGaussShear b₀ t = originalGaussShear c v - g 3 := by
    unfold originalGaussShear
    rw [hS,hRR]
    field_simp [hr]
    ring
  change originalGaussNormalFrame _ _ (c v) _ (originalGaussCz c v) (originalGaussShear c v) =
    originalUpperAffineComp g (originalGaussNormalFrame _ _ (b₀ t) _
      (originalGaussCz b₀ t) (originalGaussShear b₀ t))
  rw [hD,hZ,hp,hcval,hb₀val]
  ext i
  fin_cases i <;> simp [originalGaussNormalFrame,originalUpperAffineComp,
    originalGaussRootTransport,originalGaussParameterTranslate,a',w'] <;> ring

end PaperI
