import PaperILean.OriginalWideRibbonOriginalEndpoint
import PaperILean.VerticalRibbonJointPreparation
import PaperILean.VerticalRibbonGeometry

noncomputable section
namespace PaperI.VerticalRibbon

open Set Filter FullParentCore StrongAtlasActualConstantColumn WideRibbon
open Preparation
open PaperII.QuarticConnection
open scoped Topology ContDiff Matrix

structure VerticalEndpointData {k : ℕ} (m : ℕ) (F : CoefficientSpace k) (c : Tangent → ℝ)
    (old : ℝ → ℝ) (P W L M : ℝ) (widthPow pivotPow slopePow : ℕ) : Prop where
  cSmooth : ContDiffAt ℝ (2*k:ℕ) c 0
  cCenter : c 0=0
  cFlat : HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0
  cZZ : wideGraphZZ c=0
  root : ∀ᶠ v in 𝓝 (0:Tangent), originalNormalPhase F (m-1) ![c v,v 0,v 1]=0
  κlower : (P^pivotPow)⁻¹≤|originalNormalPhase F m 0|
  κupper : |originalNormalPhase F m 0|≤P^pivotPow
  Bnorm : coefficientEuclideanNorm F≤P^pivotPow
  slopeUpper : |wideGraphR c|+|wideGraphB c|≤P^slopePow
  slopeLower : (P^slopePow)⁻¹≤|wideGraphB c|
  prepared : PreparedWideWidths F c old W L M (P^widthPow*W) (P^widthPow)
  seedOrders : ∀ J≤2*(k-m+2), ∀ i : SeedOrder J,
    |iteratedDeriv (derivativeOrder i) old 0| * L^derivativeOrder i ≤ M*W*L^countOrder i

theorem vertical_endpoint_data_normalized {k m : ℕ} (hm : 2≤m) (F : CoefficientSpace k) (c : Tangent → ℝ)
    (g : Fin 6 → ℝ) (old : ℝ → ℝ) {P W L M : ℝ} (wp pp sp : ℕ)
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
      old W L M (P^wp*W) (P^wp))
    (hSeed : ∀ J≤2*(k-m+2), ∀ i : SeedOrder J,
      |iteratedDeriv (derivativeOrder i) old 0| * L^derivativeOrder i ≤ M*W*L^countOrder i) :
    VerticalEndpointData m (originalUpperCoefficientPullback F g) (originalGaussGraphPullback g c)
      old P W L M wp pp sp := by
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
    by rw [hRR,hBB]; exact hR,by rw [hBB]; exact hB,hPrep,hSeed⟩

theorem vertical_original_tangent_endpoint {k m : ℕ} (hm : 2≤m)
    (F : CoefficientSpace k) (c d : WideRibbon.Plane → ℝ) (p : WideRibbon.Plane) (Γ : ℝ → ℝ)
    {P W L M : ℝ} (wp pp sp : ℕ)
    (hc : ContDiffAt ℝ ∞ c p)
    (hRoot : ∀ᶠ v in 𝓝 p, originalNormalPhase F (m-1) ![c v,v.1,v.2]=0)
    (hNull : graphZZ c p+2*d p*graphYZ c p+(d p)^2*graphYY c p=0)
    (hκlow : (P^pp)⁻¹≤|originalNormalPhase F m ![c p,p.1,p.2]|)
    (hκup : |originalNormalPhase F m ![c p,p.1,p.2]|≤P^pp)
    (hF : coefficientEuclideanNorm (originalUpperCoefficientPullback F (tangentFrame c d p))≤P^pp)
    (hBtop : |graphYY c p|+|mixedCurvature c d p|≤P^sp)
    (hBloom : (P^sp)⁻¹≤|mixedCurvature c d p|)
    (hPrep : PreparedWideWidths (originalUpperCoefficientPullback F (tangentFrame c d p))
      (widePreparedGraph (tangentFrame c d p) c) (centeredSeed Γ (tangentFrame c d p)) W L
      M (P^wp*W) (P^wp))
    (hSeed : ∀ J≤2*(k-m+2), ∀ i : SeedOrder J,
      |iteratedDeriv (derivativeOrder i) (centeredSeed Γ (tangentFrame c d p)) 0| *
        L^derivativeOrder i ≤ M*W*L^countOrder i) :
    let g := tangentFrame c d p
    VerticalEndpointData m (originalUpperCoefficientPullback F g) (widePreparedGraph g c)
      (centeredSeed Γ g) P W L M wp pp sp := by
  let g := tangentFrame c d p
  let c' := c ∘ coordinatePair
  let v := coordinatePair.symm p
  have hv : v=![p.1,p.2] := coordinatePair_symm_eq p
  have he : coordinatePair v=p := coordinatePair.apply_symm_apply _
  have hv' : v=![g 4,g 5] := hv
  have hFst (a : WideRibbon.Plane) :
      fderiv ℝ c' v (coordinatePair.symm a)=fderiv ℝ c p a :=
    coordinatePair_graph_first c p a (hc.differentiableAt (by simp))
  have h2 : ContDiffAt ℝ 2 c p := hc.of_le (by decide)
  have hSnd (a b : WideRibbon.Plane) :
      fderiv ℝ (fderiv ℝ c') v (coordinatePair.symm a) (coordinatePair.symm b)=
        fderiv ℝ (fderiv ℝ c) p a b := coordinatePair_graph_second c p a b h2
  have hLoc : ContDiffAt ℝ ∞ c' v :=
    (he.symm ▸ hc : ContDiffAt ℝ ∞ c (coordinatePair v)).comp v coordinatePair.contDiff.contDiffAt
  have hRoot' : ∀ᶠ u in 𝓝 v, originalNormalPhase F (m-1) ![c' u,u 0,u 1]=0 := by
    have hT : Tendsto coordinatePair (𝓝 v) (𝓝 p) := by
      simpa only [he] using (coordinatePair.continuous.continuousAt (x:=v)).tendsto
    exact hT.eventually hRoot
  have hY : g 0=fderiv ℝ c' v ![1,0] := by
    rw [← coordinatePair_symm_eq (1,0),hFst]
    rfl
  have hZg : g 3=d p := rfl
  have hZ : g 1=fderiv ℝ c' v ![g 3,1] := by
    rw [hZg,← coordinatePair_symm_eq (d p,1),hFst]
    have hU : ((d p,1):WideRibbon.Plane)=(0,1)+d p • (1,0) := by ext <;> simp
    rw [hU,map_add,map_smul]
    rfl
  have hWideNull : fderiv ℝ (fderiv ℝ c') v ![g 3,1] ![g 3,1]=0 := by
    rw [hZg,← coordinatePair_symm_eq (d p,1),hSnd,real_hessian_direction c p h2]
    exact hNull
  have hh (a b : WideRibbon.Plane) : fderiv ℝ (fun x => fderiv ℝ c x b) p a =
      fderiv ℝ (fderiv ℝ c) p a b := by
    simpa using originalNormal_clm_apply_fderiv (fderiv ℝ c) (fun _ => b) p a
      ((h2.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)) (differentiableAt_const _)
  have hYY : fderiv ℝ (fderiv ℝ c') v ![1,0] ![1,0]=graphYY c p := by
    rw [← coordinatePair_symm_eq (1,0),hSnd]
    exact (hh _ _).symm
  have hYZ : fderiv ℝ (fderiv ℝ c') v ![1,0] ![g 3,1]=mixedCurvature c d p := by
    rw [hZg,← coordinatePair_symm_eq (1,0),← coordinatePair_symm_eq (d p,1),hSnd]
    have hU : ((d p,1):WideRibbon.Plane)=(0,1)+d p • (1,0) := by ext <;> simp
    rw [hU,map_add,map_smul,smul_eq_mul,(h2.isSymmSndFDerivAt (by norm_num)).eq (1,0) (0,1),
      ← hh (0,1) (1,0),← hh (1,0) (1,0)]
    rfl
  have hR : |fderiv ℝ (fderiv ℝ c') v ![1,0] ![1,0]|+
      |fderiv ℝ (fderiv ℝ c') v ![1,0] ![g 3,1]|≤P^sp := by rwa [hYY,hYZ]
  have hB : (P^sp)⁻¹≤|fderiv ℝ (fderiv ℝ c') v ![1,0] ![g 3,1]| := by rwa [hYZ]
  have hCC : g 2=c' v := by
    change c p=c (coordinatePair v)
    rw [he]
  exact vertical_endpoint_data_normalized hm F c' g _ wp pp sp
    (hv' ▸ hLoc.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _))
    (hv' ▸ hLoc.of_le (by decide)) (hv' ▸ hCC) (hv' ▸ hY) (hv' ▸ hZ) (hv' ▸ hWideNull)
    (hv' ▸ hRoot') hκlow hκup hF (hv' ▸ hR) (hv' ▸ hB) hPrep hSeed

end PaperI.VerticalRibbon
