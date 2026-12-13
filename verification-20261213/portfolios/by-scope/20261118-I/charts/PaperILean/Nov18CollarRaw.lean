import PaperILean.Nov18CollarQuadratic

noncomputable section
namespace PaperI.CollarVolume

open Filter ParentLift StrongAtlas StrongAtlasActualConstantColumn NullSlice WideRibbon CollarNet
open DerivativeAtlasClosure (parentAtlas coordinateJacobian normalizationConstant)
open scoped Topology Matrix

def baseRaw (k : ℕ) (hD : 6≤k) (S : Seed) :=
  baseAtlas k hD false (tangentMap S) (centeredGraphRoot k)

def liftedRaw (k r : ℕ) (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r) (S : Seed) :=
  let Γ := centeredGraphRoot (k-r)
  parentAtlas k r hr (derivativeAtlas k r hrk hD false (tangentMap S) Γ)
    (Γ ∘ graphParameters k r hrk) (tangentMap S)

def seedQuadratic (D : ℕ) (hD : 6≤D) (S : Seed) (c : Tangent → ℝ) :=
  let R := wideGraphR c/2
  let B := wideGraphB c
  let a := deriv S.a 0
  let d := S.d 0
  let v := deriv S.b 0
  quadraticDet D hD false (longCoeff R B a v) (mixedCoeff R B a d v) (crossCoeff R B d)

private theorem derivative_det {k : ℕ} {f : CoefficientSpace k → CoefficientSpace k}
    {F : CoefficientSpace k} (h : DifferentiableAt ℝ f F) :
    (coordinateJacobian f F).det=(fderiv ℝ f F).det := by
  rw [coordinateJacobian_eq_toMatrix _ _ h]
  exact LinearMap.det_toMatrix' _

theorem baseRaw_det {k : ℕ} (hk : 6≤k) {S : Seed} (hS : S.Smooth (2*k+1))
    (hS0 : S.Centered) (hJ : S.jac 0≠0)
    (F : CoefficientSpace k) (c : Tangent → ℝ) (hc : ContDiffAt ℝ 2 c 0) (hc0 : c 0=0)
    (hc1 : HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0) (hzz : wideGraphZZ c=0)
    (hRoot : ∀ᶠ v in 𝓝 (0:Tangent), originalNormalPhase F 1 ![c v,v 0,v 1]=0)
    (hκ : originalNormalPhase F 2 0≠0) :
    ContDiffAt ℝ 1 (baseRaw k hk S) F ∧
      |originalNormalPhase F 2 0|^((k-2)^2+2) * |(fderiv ℝ (baseRaw k hk S) F).det| =
      |seedQuadratic k hk S c| *|S.jac 0|^(chi k) := by
  have hS1 := Seed.smooth_lower hS (by omega : 1≤2*k+1)
  obtain ⟨M,hM⟩ := collarMatrix_equiv hS1 hJ
  obtain ⟨hFam,he⟩ := centeredBase_atlas_signed hk false F c (tangentMap S) M
    hc0 hc1 hRoot hκ (tangentMap_center hS0) (hM ▸ tangentMap_derivative hS1) (tangentMap_smooth hS)
  obtain ⟨hA,hB,hC⟩ := actual_collar_quadratic hc hc1 hzz (Seed.smooth_lower hS (by omega)) hS0
  rw [hM,collarMatrix_det hS1,hA,hB,hC,derivative_det (hFam.differentiableAt le_rfl)] at he
  refine ⟨hFam,?_⟩
  simpa only [abs_mul,abs_pow,abs_neg,baseRaw,seedQuadratic] using congrArg abs he

theorem liftedRaw_det {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r)
    (hord : k+2≤2*(k-r)) {S : Seed} (hS : S.Smooth (2*(k-r)+1))
    (hS0 : S.Centered) (hJ : S.jac 0≠0)
    (F : CoefficientSpace k) (c : Tangent → ℝ) (hc : ContDiffAt ℝ 2 c 0) (hc0 : c 0=0)
    (hc1 : HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0) (hzz : wideGraphZZ c=0)
    (hRoot : ∀ᶠ v in 𝓝 (0:Tangent), originalNormalPhase F (r+1) ![c v,v 0,v 1]=0)
    (hκ : originalNormalPhase F (r+2) 0≠0) :
    ContDiffAt ℝ 1 (liftedRaw k r hr hrk hD S) F ∧
      |originalNormalPhase F (r+2) 0|^((k-r-2)^2+2) *
        |(fderiv ℝ (liftedRaw k r hr hrk hD S) F).det| =
      |normalizationConstant k r hr| *|seedQuadratic (k-r) hD S c| *|S.jac 0|^(chi k) := by
  have hS1 := Seed.smooth_lower hS (by omega : 1≤2*(k-r)+1)
  obtain ⟨M,hM⟩ := collarMatrix_equiv hS1 hJ
  obtain ⟨hFam,he⟩ := centeredLifted_atlas_signed hr hrk hD hord false F c (tangentMap S) M
    hc0 hc1 hRoot hκ (tangentMap_center hS0) (hM ▸ tangentMap_derivative hS1) (tangentMap_smooth hS)
  obtain ⟨hA,hB,hC⟩ := actual_collar_quadratic hc hc1 hzz (Seed.smooth_lower hS (by omega)) hS0
  rw [hM,collarMatrix_det hS1,hA,hB,hC,derivative_det (hFam.differentiableAt le_rfl)] at he
  refine ⟨hFam,?_⟩
  simpa only [abs_mul,abs_pow,abs_neg,liftedRaw,seedQuadratic] using congrArg abs he

end PaperI.CollarVolume
