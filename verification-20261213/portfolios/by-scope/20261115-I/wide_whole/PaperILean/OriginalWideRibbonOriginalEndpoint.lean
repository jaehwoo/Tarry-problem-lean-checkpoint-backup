import PaperILean.OriginalWideRibbonGeometryRanges

/-! The source null graph and the source normal restriction at an actual
prepared physical point produce the atlas endpoint data. -/

noncomputable section
namespace PaperI.WideRibbon
open Set Filter FullParentCore StrongAtlasActualConstantColumn
open Preparation BoundedCharacteristic
open PaperII.QuarticConnection
open scoped Topology ContDiff Matrix

theorem wide_original_tangent_endpoint {k m : ℕ} (hm : 2≤m)
    (F : CoefficientSpace k) (c d : Plane → ℝ) (p : Plane) (Γ : ℝ → ℝ)
    {P w H : ℝ} (se wp pp sp : ℕ)
    (hc : ContDiffAt ℝ ∞ c p)
    (hRoot : ∀ᶠ v in 𝓝 p, originalNormalPhase F (m-1) ![c v,v.1,v.2]=0)
    (hNull : graphZZ c p+2*d p*graphYZ c p+(d p)^2*graphYY c p=0)
    (hκlow : (P^pp)⁻¹≤|originalNormalPhase F m ![c p,p.1,p.2]|)
    (hκup : |originalNormalPhase F m ![c p,p.1,p.2]|≤P^pp)
    (hF : coefficientEuclideanNorm (originalUpperCoefficientPullback F (tangentFrame c d p))≤P^pp)
    (hBtop : |graphYY c p|+|mixedCurvature c d p|≤P^sp)
    (hBloom : (P^sp)⁻¹≤|mixedCurvature c d p|)
    (hPrep : PreparedWideWidths (originalUpperCoefficientPullback F (tangentFrame c d p))
      (widePreparedGraph (tangentFrame c d p) c) (centeredSeed Γ (tangentFrame c d p)) w H
      (P^se) (P^wp*w) (P^wp)) :
    let g := tangentFrame c d p
    WideEndpointData m (originalUpperCoefficientPullback F g) (widePreparedGraph g c)
      (centeredSeed Γ g) P w H se wp pp sp := by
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
  exact wide_endpoint_data_normalized hm F c' g _ se wp pp sp
    (hv' ▸ hLoc.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _))
    (hv' ▸ hLoc.of_le (by decide)) (hv' ▸ hCC) (hv' ▸ hY) (hv' ▸ hZ) (hv' ▸ hWideNull)
    (hv' ▸ hRoot') hκlow hκup hF (hv' ▸ hR) (hv' ▸ hB) hPrep

end PaperI.WideRibbon
