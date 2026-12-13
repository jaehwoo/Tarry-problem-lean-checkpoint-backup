import PaperILean.OriginalWideRibbonOriginalEndpoint
import PaperILean.NullSliceParentGraph
import PaperILean.OriginalWideRibbonTagDomain

noncomputable section
namespace PaperI.CollarH3

open Set Filter FullParentCore StrongAtlasActualConstantColumn WideRibbon OrderMIncidence
open OrderMSlice NullSlice Preparation BoundedCharacteristic PaperII.QuarticConnection
open CommonNullAssignment PaperII.EndpointRangesWhole
open scoped Topology ContDiff Matrix
 
private abbrev Plane := BoundedCharacteristic.Plane

/-- Admissible numerical and root data in the actual normalized endpoint frame.
The graph is the pullback of the original selected sheet. -/
structure PhysicalEndpoint {k : ℕ} (m : ℕ) (F : CoefficientSpace k)
    (c : Tangent → ℝ) (P : ℝ) (pp sp : ℕ) : Prop where
  cSmooth : ContDiffAt ℝ (2*k:ℕ) c 0
  cCenter : c 0=0
  cFlat : HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0
  cZZ : wideGraphZZ c=0
  root : ∀ᶠ v in 𝓝 (0:Tangent), originalNormalPhase F (m-1) ![c v,v 0,v 1]=0
  κlower : (P^pp)⁻¹≤|originalNormalPhase F m 0|
  κupper : |originalNormalPhase F m 0|≤P^pp
  Bnorm : coefficientEuclideanNorm F≤P^pp
  slopeUpper : |wideGraphR c|+|wideGraphB c|≤P^sp
  slopeLower : (P^sp)⁻¹≤|wideGraphB c|

theorem PhysicalEndpoint.pivot_ne {k m pp sp : ℕ} {F : CoefficientSpace k} {c : Tangent → ℝ} {P : ℝ}
    (h : PhysicalEndpoint m F c P pp sp) (hP : 0<P) : originalNormalPhase F m 0 ≠ 0 :=
  abs_pos.mp ((inv_pos.mpr (pow_pos hP _)).trans_le h.κlower)

theorem PhysicalEndpoint.mixed_ne {k m pp sp : ℕ} {F : CoefficientSpace k} {c : Tangent → ℝ} {P : ℝ}
    (h : PhysicalEndpoint m F c P pp sp) (hm : 2≤m) (hP : 0<P) :
    rawCurvatureAt .null m F ≠ 0 := by
  have hκ := h.pivot_ne hP
  have hB : wideGraphB c ≠ 0 := abs_pos.mp ((inv_pos.mpr (pow_pos hP _)).trans_le h.slopeLower)
  have he : curvatureAt .null m F = wideGraphB c := by
    rw [curvatureAt_eq_graph .null hm F c h.cSmooth.continuousAt h.cCenter h.cFlat.fderiv h.root hκ]
    rfl
  intro hraw
  simp only [curvatureAt,hraw,neg_zero,zero_div] at he
  exact hB he.symm

theorem PhysicalEndpoint.regular {k m pp sp : ℕ} {F : CoefficientSpace k} {c : Tangent → ℝ} {P : ℝ}
    (h : PhysicalEndpoint m F c P pp sp) (hP : 0<P) : RegularGraph .null m F :=
  ⟨c,h.cSmooth.continuousAt,h.cCenter,h.cFlat.fderiv,h.root,h.pivot_ne hP,
    abs_pos.mp ((inv_pos.mpr (pow_pos hP _)).trans_le h.slopeLower)⟩

theorem PhysicalEndpoint.base_root {k pp sp : ℕ} {F : CoefficientSpace k} {c : Tangent → ℝ} {P : ℝ}
    (h : PhysicalEndpoint 2 F c P pp sp) (hP : 0<P) :
    let Γ := centeredGraphRoot k ∘ baseParentParameters k
    (F,0) ∈ tagLocalRoot 2 (2*k+1) Γ ∧ Γ (F,0)=0 ∧ (fun v => Γ (F,v)) =ᶠ[𝓝 (0:Tangent)] c := by
  obtain ⟨hz,hs,hr,he⟩ := centeredBaseParentGraph F c h.cCenter h.cSmooth.continuousAt h.root (h.pivot_ne hP)
  exact ⟨⟨hs.of_le (by exact_mod_cast (show 2*k+1≤2*k+3 by omega)),hr⟩,hz,he⟩

theorem PhysicalEndpoint.lifted_root {k r pp sp : ℕ} (hr : 1≤r) (hrk : r≤k)
    {F : CoefficientSpace k} {c : Tangent → ℝ} {P : ℝ}
    (h : PhysicalEndpoint (r+2) F c P pp sp) (hP : 0<P) :
    let D := k-r
    let Γ := centeredGraphRoot D ∘ liftedParentParameters k r hr hrk
    (F,0) ∈ tagLocalRoot (r+2) (2*D+1) Γ ∧ Γ (F,0)=0 ∧ (fun v => Γ (F,v)) =ᶠ[𝓝 (0:Tangent)] c := by
  have hq : r+2-1=r+1 := by omega
  obtain ⟨hz,hs,hroot,he⟩ := centeredLiftedParentGraph hr hrk F c h.cCenter h.cSmooth.continuousAt
    (by simpa only [hq] using h.root) (h.pivot_ne hP)
  exact ⟨⟨hs.of_le (by exact_mod_cast (show 2*(k-r)+1≤2*(k-r)+3 by omega)),by simpa only [hq] using hroot⟩,hz,he⟩

private theorem normalize_at_frame {k m : ℕ} (hm : 2≤m) (F : CoefficientSpace k) (c : Tangent → ℝ)
    (g : Fin 6 → ℝ) {P : ℝ} (pp sp : ℕ)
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
    : PhysicalEndpoint m (originalUpperCoefficientPullback F g) (originalGaussGraphPullback g c) P pp sp := by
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
    by rw [hRR,hBB]; exact hR,by rw [hBB]; exact hB⟩

private theorem original_tangent_endpoint {k m : ℕ} (hm : 2≤m)
    (F : CoefficientSpace k) (c d : Plane → ℝ) (p : Plane)
    {P : ℝ} (pp sp : ℕ)
    (hc : ContDiffAt ℝ ∞ c p)
    (hRoot : ∀ᶠ v in 𝓝 p, originalNormalPhase F (m-1) ![c v,v.1,v.2]=0)
    (hNull : graphZZ c p+2*d p*graphYZ c p+(d p)^2*graphYY c p=0)
    (hκlow : (P^pp)⁻¹≤|originalNormalPhase F m ![c p,p.1,p.2]|)
    (hκup : |originalNormalPhase F m ![c p,p.1,p.2]|≤P^pp)
    (hF : coefficientEuclideanNorm (originalUpperCoefficientPullback F (tangentFrame c d p))≤P^pp)
    (hBtop : |graphYY c p|+|mixedCurvature c d p|≤P^sp)
    (hBloom : (P^sp)⁻¹≤|mixedCurvature c d p|)
    : let g := tangentFrame c d p
      PhysicalEndpoint m (originalUpperCoefficientPullback F g) (widePreparedGraph g c) P pp sp := by
  let g := tangentFrame c d p
  let c' := c ∘ coordinatePair
  let v := coordinatePair.symm p
  have hv : v=![p.1,p.2] := coordinatePair_symm_eq p
  have he : coordinatePair v=p := coordinatePair.apply_symm_apply _
  have hv' : v=![g 4,g 5] := hv
  have hFst (a : Plane) :
      fderiv ℝ c' v (coordinatePair.symm a)=fderiv ℝ c p a :=
    coordinatePair_graph_first c p a (hc.differentiableAt (by simp))
  have h2 : ContDiffAt ℝ 2 c p := hc.of_le (by decide)
  have hSnd (a b : Plane) :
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
    have hU : ((d p,1):Plane)=(0,1)+d p • (1,0) := by ext <;> simp
    rw [hU,map_add,map_smul]
    rfl
  have hWideNull : fderiv ℝ (fderiv ℝ c') v ![g 3,1] ![g 3,1]=0 := by
    rw [hZg,← coordinatePair_symm_eq (d p,1),hSnd,real_hessian_direction c p h2]
    exact hNull
  have hh (a b : Plane) : fderiv ℝ (fun x => fderiv ℝ c x b) p a =
      fderiv ℝ (fderiv ℝ c) p a b := by
    simpa using originalNormal_clm_apply_fderiv (fderiv ℝ c) (fun _ => b) p a
      ((h2.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)) (differentiableAt_const _)
  have hYY : fderiv ℝ (fderiv ℝ c') v ![1,0] ![1,0]=graphYY c p := by
    rw [← coordinatePair_symm_eq (1,0),hSnd]
    exact (hh _ _).symm
  have hYZ : fderiv ℝ (fderiv ℝ c') v ![1,0] ![g 3,1]=mixedCurvature c d p := by
    rw [hZg,← coordinatePair_symm_eq (1,0),← coordinatePair_symm_eq (d p,1),hSnd]
    have hU : ((d p,1):Plane)=(0,1)+d p • (1,0) := by ext <;> simp
    rw [hU,map_add,map_smul,smul_eq_mul,(h2.isSymmSndFDerivAt (by norm_num)).eq (1,0) (0,1),
      ← hh (0,1) (1,0),← hh (1,0) (1,0)]
    rfl
  have hR : |fderiv ℝ (fderiv ℝ c') v ![1,0] ![1,0]|+
      |fderiv ℝ (fderiv ℝ c') v ![1,0] ![g 3,1]|≤P^sp := by rwa [hYY,hYZ]
  have hB : (P^sp)⁻¹≤|fderiv ℝ (fderiv ℝ c') v ![1,0] ![g 3,1]| := by rwa [hYZ]
  have hCC : g 2=c' v := by
    change c p=c (coordinatePair v)
    rw [he]
  exact normalize_at_frame hm F c' g pp sp
    (hv' ▸ hLoc.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _))
    (hv' ▸ hLoc.of_le (by decide)) (hv' ▸ hCC) (hv' ▸ hY) (hv' ▸ hZ) (hv' ▸ hWideNull)
    (hv' ▸ hRoot') hκlow hκup hF (hv' ▸ hR) (hv' ▸ hB)

/-- At one good point, center the original coefficients at the fixed label and
use the actual relative endpoint frame. The pullback and all four monomial
zero rows refer to those same coefficients. -/
theorem physical_endpoint_at_anchor {k m : ℕ} (hm : 2≤m) (hk : m+1≤k)
    (F : CoefficientSpace k) (anchor : Fin 6 → ℝ) (c d : Plane → ℝ) (p : Plane)
    {P : ℝ} (hP : 0<P) (pp sp : ℕ) (hc : ContDiffAt ℝ ∞ c p)
    (hRoot : ∀ᶠ q in 𝓝 p, originalNormalPhase F (m-1) ![c q,q.1,q.2]=0)
    (hNull : graphZZ c p+2*d p*graphYZ c p+(d p)^2*graphYY c p=0)
    (hl : (P^pp)⁻¹≤|originalNormalPhase F m ![c p,p.1,p.2]|)
    (hu : |originalNormalPhase F m ![c p,p.1,p.2]|≤P^pp)
    (hb : coefficientEuclideanNorm (originalUpperCoefficientPullback F (endpointFrame c d p))≤P^pp)
    (htop : |graphYY c p|+|mixedCurvature c d p|≤P^sp) (hlow : (P^sp)⁻¹≤|mixedCurvature c d p|) :
    let g := fixedEndpointFrame anchor c d p
    let J := originalUpperCoefficientPullback (originalUpperCoefficientPullback F anchor) g
    let c' := originalGaussGraphPullback g (originalGaussGraphPullback anchor (fun v : Tangent => c (v 0,v 1)))
    (∀ i, J (rowIndex .null hm hk i)=0) ∧ PhysicalEndpoint m J c' P pp sp := by
  let g := endpointFrame c d p
  let rg := fixedEndpointFrame anchor c d p
  have hr := endpoint_fixed_relative anchor c d p
  have hF := originalUpperCoefficientPullback_relative F anchor g
  have hC := chosen_fixed_graph_pullback_relative anchor g (fun v : Tangent => c (v 0,v 1))
  have hκ := abs_pos.mp ((inv_pos.mpr (pow_pos hP pp)).trans_le hl)
  have hR := wide_physical_rows_actual_tangent hm hk F c d p (hc.of_le (by decide)) hRoot hκ hNull
  have hx := original_tangent_endpoint hm F c d p pp sp hc hRoot hNull hl hu hb htop hlow
  dsimp only
  rw [hr,hF,hC]
  exact ⟨hR,hx⟩

end PaperI.CollarH3
