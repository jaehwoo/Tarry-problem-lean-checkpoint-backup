import PaperILean.OriginalWideRibbonWhole
import PaperILean.OriginalGaussFrozenBodyBounds
import PaperILean.PaperIIQuarticConnection

/-! The actual physical graph in the selected endpoint frame. The
second derivative is pulled along the unchanged null direction. -/

noncomputable section
namespace PaperI.WideRibbon
open Filter Set StrongAtlasActualConstantColumn
open scoped Topology Matrix

theorem physical_wide_graph_hessian (g : Fin 6 → ℝ) (c : Tangent → ℝ) (u v : Tangent)
    (hc : ContDiffAt ℝ 2 c (originalGaussGraphBaseChange g 0)) :
    fderiv ℝ (fderiv ℝ (originalGaussGraphPullback g c)) 0 u v =
      fderiv ℝ (fderiv ℝ c) (originalGaussGraphBaseChange g 0)
        (originalGaussBaseLinear g u) (originalGaussBaseLinear g v) := by
  let b := originalGaussGraphBaseChange g
  let L := originalGaussBaseLinear g
  let c' := originalGaussGraphPullback g c
  let f := fun y => fderiv ℝ c y (L v)
  let a := g 0*v 0+g 1*v 1
  have hc' : ContDiffAt ℝ 2 c' 0 := originalGaussGraphPullback_contDiffAt g c 0 2 hc
  have hNear : ∀ᶠ y in 𝓝 (0:Tangent), DifferentiableAt ℝ c (b y) := by
    filter_upwards [(originalGaussGraphBaseChange_hasFDerivAt g 0).continuousAt.eventually
      (hc.eventually (by norm_num))] with y hy
    exact hy.differentiableAt (by norm_num)
  have hG : (fun y => fderiv ℝ c' y v) =ᶠ[𝓝 (0:Tangent)] fun y => f (b y)-a := by
    filter_upwards [hNear] with y hy
    rw [originalGaussGraphPullback_fderiv c g y v hy]
    simp only [b,f,L,a,originalGaussBaseLinear_apply]
    ring
  have hf : DifferentiableAt ℝ f (b 0) :=
    ((hc.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hcomp := (hf.hasFDerivAt.comp 0 (originalGaussGraphBaseChange_hasFDerivAt g 0)).sub_const a
  rw [← originalGauss_partial_fderiv c' 0 v u hc',hG.fderiv_eq]
  change fderiv ℝ (fun y => (f ∘ b) y-a) 0 u = _
  rw [hcomp.fderiv]
  change fderiv ℝ f (b 0) (L u) = _
  exact originalGauss_partial_fderiv c (b 0) (L v) (L u) hc

theorem wide_endpoint_data_normalized {k m : ℕ} (hm : 2≤m) (F : CoefficientSpace k) (c : Tangent → ℝ)
    (g : Fin 6 → ℝ) (old : ℝ → ℝ) {P w H : ℝ} (se wp pp sp : ℕ)
    (hc : ContDiffAt ℝ (2*k:ℕ) c ![g 4,g 5]) (hc2 : ContDiffAt ℝ 2 c ![g 4,g 5])
    (hC : g 2=c ![g 4,g 5]) (hY : g 0=fderiv ℝ c ![g 4,g 5] ![1,0])
    (hZ : g 1=fderiv ℝ c ![g 4,g 5] ![g 3,1])
    (hNull : fderiv ℝ (fderiv ℝ c) ![g 4,g 5] ![g 3,1] ![g 3,1]=0)
    (hRoot : ∀ᶠ v in 𝓝 (![g 4,g 5]:Tangent), originalNormalPhase F (m-1) ![c v,v 0,v 1]=0)
    (hκlow : (P^pp)⁻¹≤|originalNormalPhase F m ![g 2,g 4,g 5]|)
    (hκup : |originalNormalPhase F m ![g 2,g 4,g 5]|≤P^pp)
    (hJ : coefficientEuclideanNorm (originalUpperCoefficientPullback F g)≤P^pp)
    (hR : |fderiv ℝ (fderiv ℝ c) ![g 4,g 5] ![1,0] ![1,0]|+
      |fderiv ℝ (fderiv ℝ c) ![g 4,g 5] ![1,0] ![g 3,1]|≤P^sp)
    (hB : (P^sp)⁻¹≤|fderiv ℝ (fderiv ℝ c) ![g 4,g 5] ![1,0] ![g 3,1]|)
    (hPrep : PreparedWideWidths (originalUpperCoefficientPullback F g) (originalGaussGraphPullback g c)
      old w H (P^se) (P^wp*w) (P^wp)) :
    WideEndpointData m (originalUpperCoefficientPullback F g) (originalGaussGraphPullback g c)
      old P w H se wp pp sp := by
  let c' := originalGaussGraphPullback g c
  let b := originalGaussGraphBaseChange g
  let p : Tangent := ![g 4,g 5]
  have hb : originalGaussGraphBaseChange g 0 = ![g 4,g 5] := by
    funext i
    fin_cases i <;> simp [originalGaussGraphBaseChange]
  have hs : ContDiffAt ℝ (2*k:ℕ) c' 0 := originalGaussGraphPullback_contDiffAt g c 0 _ (hb.symm ▸ hc)
  have hs2 : ContDiffAt ℝ 2 c' 0 := originalGaussGraphPullback_contDiffAt g c 0 _ (hb.symm ▸ hc2)
  have hc0 : c' 0=0 := by
    unfold c' originalGaussGraphPullback
    change c (b 0)-g 0*(0:Tangent) 0-g 1*(0:Tangent) 1-g 2 = 0
    change c (originalGaussGraphBaseChange g 0)-_ -_ -_ = _
    rw [hb,hC]
    simp [p]
  have hDiff : DifferentiableAt ℝ c (originalGaussGraphBaseChange g 0) :=
    by rw [hb]; exact hc2.differentiableAt (by norm_num)
  have hDY : fderiv ℝ c' 0 (![1,0]:Tangent)=0 := by
    rw [originalGaussGraphPullback_fderiv c g 0 _ hDiff,hb]
    simpa only [p,Matrix.cons_val_zero,Matrix.cons_val_one,mul_zero,mul_one,add_zero,sub_zero,
      sub_eq_zero] using hY.symm
  have hDZ : fderiv ℝ c' 0 (![0,1]:Tangent)=0 := by
    rw [originalGaussGraphPullback_fderiv c g 0 _ hDiff,hb]
    simpa only [p,Matrix.cons_val_zero,Matrix.cons_val_one,mul_zero,mul_one,zero_add,sub_zero,
      sub_eq_zero] using hZ.symm
  have hDc : fderiv ℝ c' 0=0 := by
    ext u : 1
    rw [originalGauss_linear_apply_two,hDY,hDZ]
    simp
  have hFlat : HasFDerivAt c' (0:Tangent→L[ℝ]ℝ) 0 := hDc ▸ (hs2.differentiableAt (by norm_num)).hasFDerivAt
  have hYv : (Pi.single (0:Fin 2) (1:ℝ))=![1,0] := by ext i; fin_cases i <;> simp [Pi.single_apply]
  have hZv : (Pi.single (1:Fin 2) (1:ℝ))=![0,1] := by ext i; fin_cases i <;> simp [Pi.single_apply]
  have hPull (u v : Tangent) := physical_wide_graph_hessian g c u v (hb.symm ▸ hc2)
  have hyr : originalGaussBaseLinear g ![1,0] = ![1,0] := by simp [originalGaussBaseLinear_apply]
  have hzr : originalGaussBaseLinear g ![0,1] = ![g 3,1] := by simp [originalGaussBaseLinear_apply]
  have hRR : wideGraphR c' = fderiv ℝ (fderiv ℝ c) p ![1,0] ![1,0] := by
    change fderiv ℝ (fderiv ℝ c') 0 (Pi.single 0 1) (Pi.single 0 1) = _
    rw [hYv,hPull,hb,hyr]
  have hBB : wideGraphB c' = fderiv ℝ (fderiv ℝ c) p ![1,0] ![g 3,1] := by
    change fderiv ℝ (fderiv ℝ c') 0 (Pi.single 0 1) (Pi.single 1 1) = _
    rw [hYv,hZv,hPull,hb,hyr,hzr]
  have hZZ : wideGraphZZ c'=0 := by
    change fderiv ℝ (fderiv ℝ c') 0 (Pi.single 1 1) (Pi.single 1 1) = _
    rw [hZv,hPull,hb,hzr]
    exact hNull
  have hLoc : ∀ᶠ v in 𝓝 (0:Tangent),
      originalNormalPhase (originalUpperCoefficientPullback F g) (m-1) ![c' v,v 0,v 1]=0 := by
    have hT : Tendsto b (𝓝 (0:Tangent)) (𝓝 p) := by
      simpa only [hb] using (originalGaussGraphBaseChange_hasFDerivAt g 0).continuousAt.tendsto
    filter_upwards [hT.eventually hRoot] with v hv
    rw [originalUpperCoefficientPullback_graph_root F g (m-1) (by omega) c v]
    exact hv
  have hκ : originalNormalPhase (originalUpperCoefficientPullback F g) m 0 =
      originalNormalPhase F m ![g 2,g 4,g 5] := by
    rw [originalUpperCoefficientPullback_normal F g m (by omega)]
    congr 1
    funext i
    fin_cases i <;> simp [originalUpperAffineEval]
  exact ⟨hs,hc0,hFlat,hZZ,hLoc,by rwa [hκ], by rwa [hκ],hJ,
    by rw [hRR,hBB]; exact hR,by rw [hBB]; exact hB,hPrep⟩

end PaperI.WideRibbon
