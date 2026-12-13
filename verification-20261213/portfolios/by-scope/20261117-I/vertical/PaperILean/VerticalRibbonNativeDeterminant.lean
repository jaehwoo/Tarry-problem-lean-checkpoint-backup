import PaperILean.VerticalRibbonGraphRestoration
import PaperILean.VerticalRibbonChartDeterminant
import PaperILean.OriginalWideRibbonNativeDeterminant

noncomputable section
namespace PaperI.VerticalRibbon

open Filter MvPolynomial ParentLift StrongAtlas StrongAtlasActualConstantColumn NullSlice WideRibbon
open DeterminantChartDichotomy
open DerivativeAtlasClosure (parentAtlas coordinateJacobian normalizationConstant)
open scoped Topology Matrix

private def swapAxesLinear : Tangent →L[ℝ] Tangent :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj 1, ContinuousLinearMap.proj 0]

private theorem swapAxesLinear_apply (v : Tangent) : swapAxesLinear v = swapAxes v := by
  funext i
  fin_cases i <;> rfl

private def swapAxesEquiv : Tangent ≃L[ℝ] Tangent where
  toLinearEquiv :=
    { toFun := swapAxesLinear
      invFun := swapAxesLinear
      map_add' := swapAxesLinear.map_add
      map_smul' := swapAxesLinear.map_smul
      left_inv := fun _ => by
        rw [swapAxesLinear_apply,swapAxesLinear_apply]
        funext i
        fin_cases i <;> rfl
      right_inv := fun _ => by
        rw [swapAxesLinear_apply,swapAxesLinear_apply]
        funext i
        fin_cases i <;> rfl }
  continuous_toFun := swapAxesLinear.continuous
  continuous_invFun := swapAxesLinear.continuous

def verticalTangentEquiv (e : ℝ) : Tangent ≃L[ℝ] Tangent :=
  swapAxesEquiv.trans (wideTangentShearEquiv e)

theorem verticalTangentEquiv_apply (e : ℝ) (v : Tangent) :
    (verticalTangentEquiv e : Tangent →L[ℝ] Tangent) v =
      ![v 1+e*v 0,v 0] := by
  change wideTangentShear e (swapAxesLinear v) = _
  rw [swapAxesLinear_apply]
  funext i
  fin_cases i <;> rfl

theorem verticalTangentEquiv_det (e : ℝ) :
    (tangentialMatrix (verticalTangentEquiv e : Tangent →L[ℝ] Tangent)).det = -1 := by
  rw [Matrix.det_fin_two]
  simp [tangentialMatrix,verticalTangentEquiv_apply,Pi.single_apply]

theorem vertical_tag_shear_data {J : ℕ} (hJ : 1≤J) (cs W L : ℝ)
    (a : SeedOrder J → ℤ) (t : ℝ) (N : ℕ) :
    let p := fixedWideSeedPolynomial cs W L a t
    let e := rounded cs W L a (.inl ()) + t*W/L
    let ψ := verticalCoordinates p
    ψ 0=0 ∧ ContDiffAt ℝ N ψ 0 ∧ HasFDerivAt ψ (verticalTangentEquiv e : Tangent →L[ℝ] Tangent) 0 := by
  dsimp only
  obtain ⟨h0,hN,h1⟩ := tag_shear_data hJ cs W L a t N
  have hSwap : (swapAxesLinear : Tangent → Tangent) = swapAxes := funext swapAxesLinear_apply
  have hAt : swapAxes 0=0 := hSwap ▸ map_zero swapAxesLinear
  refine ⟨by rw [verticalCoordinates,Function.comp_apply,hAt,h0],?_,?_⟩
  · unfold verticalCoordinates
    rw [← hSwap]
    exact (show ContDiffAt ℝ N (shearCoordinates (fixedWideSeedPolynomial cs W L a t)) (swapAxesLinear 0) by
      simpa only [map_zero] using hN).comp 0 swapAxesLinear.contDiff.contDiffAt
  · unfold verticalCoordinates
    rw [← hSwap]
    have hAt' : HasFDerivAt (shearCoordinates (fixedWideSeedPolynomial cs W L a t))
      (wideTangentShear (rounded cs W L a (.inl ()) + t*W/L)) (swapAxesLinear 0) := by
      simpa only [map_zero] using h1
    exact hAt'.comp 0 swapAxesLinear.hasFDerivAt

theorem vertical_tag_quadratic {J : ℕ} (hJ : 1≤J) (cs W L : ℝ)
    (a : SeedOrder J → ℤ) (t : ℝ) (c : Tangent → ℝ)
    (hc : ContDiffAt ℝ 2 c 0) (hc1 : HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0)
    (hZZ : wideGraphZZ c=0) :
    let p := fixedWideSeedPolynomial cs W L a t
    let e := rounded cs W L a (.inl ()) + t*W/L
    let f := c ∘ verticalCoordinates p
    spatialTaylorCoeff 2 0 f = longA (wideGraphB c) (wideGraphR c) e ∧
    spatialTaylorCoeff 1 1 f = longMixed (wideGraphB c) (wideGraphR c) e ∧
    spatialTaylorCoeff 0 2 f = longC (wideGraphR c) := by
  dsimp only
  let p := fixedWideSeedPolynomial cs W L a t
  let e := rounded cs W L a (.inl ()) + t*W/L
  obtain ⟨h0,h2,h1⟩ := tag_shear_data hJ cs W L a t 2
  obtain ⟨ha,hb,hc'⟩ := actual_wide_quadratic_readout hc hc1 hZZ h2 h0 h1
  have hs : ContDiffAt ℝ 2 (c ∘ shearCoordinates p) 0 :=
    (show ContDiffAt ℝ 2 c (shearCoordinates p 0) by rwa [h0]).comp 0 h2
  change spatialTaylorCoeff 2 0 ((c ∘ shearCoordinates p) ∘ swapAxes) = _ ∧
    spatialTaylorCoeff 1 1 ((c ∘ shearCoordinates p) ∘ swapAxes) = _ ∧
    spatialTaylorCoeff 0 2 ((c ∘ shearCoordinates p) ∘ swapAxes) = _
  rw [spatialTaylorCoeff_swap 2 0 (by simpa using hs),
    spatialTaylorCoeff_swap 1 1 (by simpa using hs),
    spatialTaylorCoeff_swap 0 2 (by simpa using hs),ha,hb,hc']
  exact ⟨by unfold longA; ring, rfl, rfl⟩

private theorem abs_derivative_det {k : ℕ} {raw : CoefficientSpace k → CoefficientSpace k}
    {F : CoefficientSpace k} (h : DifferentiableAt ℝ raw F) :
    |(coordinateJacobian raw F).det| = |(fderiv ℝ raw F).det| := by
  rw [coordinateJacobian_eq_toMatrix _ _ h]
  change |(LinearMap.toMatrix' (fderiv ℝ raw F).toLinearMap).det| =
    |LinearMap.det (fderiv ℝ raw F).toLinearMap|
  rw [LinearMap.det_toMatrix']

theorem fixed_vertical_base_determinant {k J : ℕ} (hD : 6≤k) (w : Bool) (hJ : 1≤J) (cs W L : ℝ)
    (a : SeedOrder J → ℤ) (t : ℝ) (F : CoefficientSpace k) (c : Tangent → ℝ)
    (hc : ContDiffAt ℝ 2 c 0) (hc0 : c 0=0)
    (hc1 : HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0) (hZZ : wideGraphZZ c=0)
    (hRoot : ∀ᶠ v in 𝓝 (0:Tangent), originalNormalPhase F 1 ![c v,v 0,v 1] = 0)
    (hκ : originalNormalPhase F 2 0≠0) :
    let P := fixedWideSeedPolynomial cs W L a t
    let E := rounded cs W L a (.inl ()) + t*W/L
    let raw := baseAtlas k hD w (verticalCoordinates P) (centeredGraphRoot k)
    ContDiffAt ℝ 1 raw F ∧
      |originalNormalPhase F 2 0|^((k-2)^2+2) * |(fderiv ℝ raw F).det| =
        |quadraticDet k hD w (longA (wideGraphB c) (wideGraphR c) E) (longMixed (wideGraphB c) (wideGraphR c) E)
          (longC (wideGraphR c))| := by
  let P := fixedWideSeedPolynomial cs W L a t
  let E := rounded cs W L a (.inl ()) + t*W/L
  let ψ := verticalCoordinates P
  let raw := baseAtlas k hD w ψ (centeredGraphRoot k)
  obtain ⟨hψ0,hψ,hψ1⟩ := vertical_tag_shear_data hJ cs W L a t (2*k+1)
  obtain ⟨hFam,hSign⟩ := centeredBase_atlas_signed hD w F c ψ (verticalTangentEquiv E)
    hc0 hc1 hRoot hκ hψ0 hψ1 hψ
  refine ⟨hFam,?_⟩
  obtain ⟨ha,hb,hc'⟩ := vertical_tag_quadratic hJ cs W L a t c hc hc1 hZZ
  rw [ha,hb,hc',verticalTangentEquiv_det] at hSign
  have hAbs := congrArg abs hSign
  rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_derivative_det (hFam.differentiableAt le_rfl),
    abs_pow,abs_neg,abs_one,one_pow,mul_one] at hAbs
  exact hAbs

theorem fixed_vertical_lifted_determinant {k r J : ℕ} (hr : 1≤r) (hrk : r≤k)
    (hD : 6≤k-r) (hord : k+2≤2*(k-r)) (w : Bool) (hJ : 1≤J) (cs W L : ℝ)
    (a : SeedOrder J → ℤ) (t : ℝ) (F : CoefficientSpace k) (c : Tangent → ℝ)
    (hc : ContDiffAt ℝ 2 c 0) (hc0 : c 0=0)
    (hc1 : HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0) (hZZ : wideGraphZZ c=0)
    (hRoot : ∀ᶠ v in 𝓝 (0:Tangent), originalNormalPhase F (r+1) ![c v,v 0,v 1] = 0)
    (hκ : originalNormalPhase F (r+2) 0≠0) :
    let D := k-r
    let P := fixedWideSeedPolynomial cs W L a t
    let ψ := verticalCoordinates P
    let E := rounded cs W L a (.inl ()) + t*W/L
    let Γ := centeredGraphRoot D
    let raw := parentAtlas k r hr (derivativeAtlas k r hrk hD w ψ Γ) (Γ ∘ graphParameters k r hrk) ψ
    ContDiffAt ℝ 1 raw F ∧
      |originalNormalPhase F (r+2) 0|^((D-2)^2+2) * |(fderiv ℝ raw F).det| =
        |normalizationConstant k r hr| * |quadraticDet D hD w
          (longA (wideGraphB c) (wideGraphR c) E) (longMixed (wideGraphB c) (wideGraphR c) E)
          (longC (wideGraphR c))| := by
  let D := k-r
  let P := fixedWideSeedPolynomial cs W L a t
  let ψ := verticalCoordinates P
  let E := rounded cs W L a (.inl ()) + t*W/L
  obtain ⟨hψ0,hψ,hψ1⟩ := vertical_tag_shear_data hJ cs W L a t (2*D+1)
  obtain ⟨hFam,hSign⟩ := centeredLifted_atlas_signed hr hrk hD hord w F c ψ (verticalTangentEquiv E)
    hc0 hc1 hRoot hκ hψ0 hψ1 hψ
  refine ⟨hFam,?_⟩
  obtain ⟨ha,hb,hc'⟩ := vertical_tag_quadratic hJ cs W L a t c hc hc1 hZZ
  rw [ha,hb,hc',verticalTangentEquiv_det] at hSign
  have hAbs := congrArg abs hSign
  rw [abs_mul,abs_mul,abs_mul,abs_pow,abs_neg,abs_derivative_det (hFam.differentiableAt le_rfl),
    abs_pow,abs_neg,abs_one,one_pow,mul_one] at hAbs
  exact hAbs

end PaperI.VerticalRibbon
