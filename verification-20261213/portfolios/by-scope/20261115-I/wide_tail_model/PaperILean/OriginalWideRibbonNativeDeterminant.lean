import PaperILean.OriginalWideRibbonFixedSeed
import PaperILean.OriginalWideActualQuadratic
import PaperILean.NullSliceNativeDet

/-! The ordinary determinant on the same fixed polynomial atlas used for
the output box. Only the original pivot powers and fixed normal-coordinate
factor accompany the sampled quadratic factor. -/

noncomputable section
namespace PaperI.WideRibbon
open Filter MvPolynomial
open scoped Topology Matrix
open ParentLift StrongAtlas StrongAtlasActualConstantColumn NullSlice
open DerivativeAtlasClosure (parentAtlas coordinateJacobian normalizationConstant)

private theorem shearCoordinates_eval_single (P : SeedPolynomial) :
    shearCoordinates P = wideActualShear (fun t => eval (fun _ : Fin 1 => t) P) := by
  funext v
  have h : eval v (liftVertical P) = eval (fun _ : Fin 1 => v 1) P := by
    unfold liftVertical
    rw [eval_rename]
    congr 1
  simp only [shearCoordinates,wideActualShear,h]

theorem tag_shear_data {k : ℕ} (hk : 1≤k) (cs w H : ℝ)
    (a : SeedOrder k → ℤ) (t : ℝ) (n : ℕ) :
    let P := fixedWideSeedPolynomial cs w H a t
    let ψ := shearCoordinates P
    let E := rounded cs w H a (.inl ()) + t*w/H
    ψ 0=0 ∧ ContDiffAt ℝ n ψ 0 ∧ HasFDerivAt ψ (wideTangentShear E) 0 := by
  dsimp only
  let P := fixedWideSeedPolynomial cs w H a t
  let s := fun v : ℝ => eval (fun _ : Fin 1 => v) P
  have hs : ContDiff ℝ n s := by
    have he : s = CollarNet.taylor k (fixedSeedDerivative cs w H a t) := by
      funext v
      exact fixedWideSeedPolynomial_eval cs w H a t v
    rw [he]
    exact CollarNet.taylor_smooth _ _ _
  have hd : DifferentiableAt ℝ s 0 := by
    have he : s = CollarNet.taylor k (fixedSeedDerivative cs w H a t) := by
      funext v
      exact fixedWideSeedPolynomial_eval cs w H a t v
    rw [he]
    exact (CollarNet.taylor_smooth _ _ 1).differentiable (by norm_num) 0
  refine ⟨shearCoordinates_center _ (fixedWideSeedPolynomial_center cs w H a t),
    (shearCoordinates_contDiff _ n).contDiffAt,?_⟩
  rw [shearCoordinates_eval_single]
  apply wideActualShear_hasFDerivAt
  have hE := fixedWideSeedPolynomial_first hk cs w H a t
  change deriv s 0 = _ at hE
  rw [← hE]
  exact hd.hasDerivAt

private theorem abs_derivative_det {k : ℕ} {raw : CoefficientSpace k → CoefficientSpace k}
    {F : CoefficientSpace k} (h : DifferentiableAt ℝ raw F) :
    |(coordinateJacobian raw F).det| = |(fderiv ℝ raw F).det| := by
  rw [coordinateJacobian_eq_toMatrix _ _ h]
  change |(LinearMap.toMatrix' (fderiv ℝ raw F).toLinearMap).det| =
    |LinearMap.det (fderiv ℝ raw F).toLinearMap|
  rw [LinearMap.det_toMatrix']

theorem fixed_wide_base_determinant {k : ℕ} (hD : 6≤k) (cs w H : ℝ)
    (a : SeedOrder k → ℤ) (t : ℝ) (F : CoefficientSpace k) (c : Tangent → ℝ)
    (hc : ContDiffAt ℝ 2 c 0) (hc0 : c 0=0)
    (hc1 : HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0) (hZZ : wideGraphZZ c=0)
    (hRoot : ∀ᶠ v in 𝓝 (0:Tangent), originalNormalPhase F 1 ![c v,v 0,v 1] = 0)
    (hκ : originalNormalPhase F 2 0≠0) :
    let P := fixedWideSeedPolynomial cs w H a t
    let E := rounded cs w H a (.inl ()) + t*w/H
    let raw := baseAtlas k hD false (shearCoordinates P) (centeredGraphRoot k)
    ContDiffAt ℝ 1 raw F ∧
      |originalNormalPhase F 2 0|^((k-2)^2+2) * |(fderiv ℝ raw F).det| =
        |quadraticDet k hD false (wideGraphR c/2) (wideGraphB c+wideGraphR c*E)
          (wideGraphB c*E+(wideGraphR c/2)*E^2)| := by
  let P := fixedWideSeedPolynomial cs w H a t
  let E := rounded cs w H a (.inl ()) + t*w/H
  let ψ := shearCoordinates P
  let raw := baseAtlas k hD false ψ (centeredGraphRoot k)
  obtain ⟨hψ0,hψ,hψ1⟩ := tag_shear_data (k:=k) (by omega) cs w H a t (2*k+1)
  obtain ⟨hFam,hSign⟩ := centeredBase_atlas_signed hD false F c ψ (wideTangentShearEquiv E)
    hc0 hc1 hRoot hκ hψ0 (wideTangentShearEquiv_clm E ▸ hψ1) hψ
  refine ⟨hFam,?_⟩
  obtain ⟨ha,hb,hc'⟩ := actual_wide_quadratic_readout hc hc1 hZZ
    (hψ.of_le (by exact_mod_cast (show 2≤2*k+1 by omega))) hψ0 hψ1
  rw [ha,hb,hc',wideTangentShearEquiv_clm,wideTangentShear_det,one_pow,mul_one] at hSign
  have hAbs := congrArg abs hSign
  rwa [abs_mul,abs_pow,abs_neg,abs_derivative_det (hFam.differentiableAt le_rfl)] at hAbs

theorem fixed_wide_lifted_determinant {k r : ℕ} (hr : 1≤r) (hrk : r≤k)
    (hD : 6≤k-r) (hord : k+2≤2*(k-r)) (cs w H : ℝ)
    (a : SeedOrder k → ℤ) (t : ℝ) (F : CoefficientSpace k) (c : Tangent → ℝ)
    (hc : ContDiffAt ℝ 2 c 0) (hc0 : c 0=0)
    (hc1 : HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0) (hZZ : wideGraphZZ c=0)
    (hRoot : ∀ᶠ v in 𝓝 (0:Tangent), originalNormalPhase F (r+1) ![c v,v 0,v 1] = 0)
    (hκ : originalNormalPhase F (r+2) 0≠0) :
    let D := k-r
    let P := fixedWideSeedPolynomial cs w H a t
    let ψ := shearCoordinates P
    let E := rounded cs w H a (.inl ()) + t*w/H
    let Γ := centeredGraphRoot D
    let raw := parentAtlas k r hr (derivativeAtlas k r hrk hD false ψ Γ) (Γ ∘ graphParameters k r hrk) ψ
    ContDiffAt ℝ 1 raw F ∧
      |originalNormalPhase F (r+2) 0|^((D-2)^2+2) * |(fderiv ℝ raw F).det| =
        |normalizationConstant k r hr| * |quadraticDet D hD false
          (wideGraphR c/2) (wideGraphB c+wideGraphR c*E) (wideGraphB c*E+(wideGraphR c/2)*E^2)| := by
  let D := k-r
  let P := fixedWideSeedPolynomial cs w H a t
  let ψ := shearCoordinates P
  let E := rounded cs w H a (.inl ()) + t*w/H
  obtain ⟨hψ0,hψ,hψ1⟩ := tag_shear_data (k:=k) (by omega) cs w H a t (2*D+1)
  obtain ⟨hFam,hSign⟩ := centeredLifted_atlas_signed hr hrk hD hord false F c ψ (wideTangentShearEquiv E)
    hc0 hc1 hRoot hκ hψ0 (wideTangentShearEquiv_clm E ▸ hψ1) hψ
  refine ⟨hFam,?_⟩
  obtain ⟨ha,hb,hc'⟩ := actual_wide_quadratic_readout hc hc1 hZZ
    (hψ.of_le (by exact_mod_cast (show 2≤2*D+1 by omega))) hψ0 hψ1
  rw [ha,hb,hc',wideTangentShearEquiv_clm,wideTangentShear_det,one_pow,mul_one] at hSign
  have hAbs := congrArg abs hSign
  rwa [abs_mul,abs_mul,abs_pow,abs_neg,abs_derivative_det (hFam.differentiableAt le_rfl)] at hAbs

end PaperI.WideRibbon
