import PaperILean.Nov18CollarChart
import PaperILean.Nov18CollarMap
import PaperILean.NullSliceNativeDet
import PaperILean.OriginalWideActualQuadratic

noncomputable section
namespace PaperI.CollarVolume

open Filter ParentLift StrongAtlas StrongAtlasActualConstantColumn NullSlice WideRibbon CollarNet
open DerivativeAtlasClosure (parentAtlas coordinateJacobian normalizationConstant)
open scoped Topology Matrix

private abbrev horizontal : Tangent := Pi.single 0 1
private abbrev longitudinal : Tangent := Pi.single 1 1

private theorem spatial20 (f : Tangent → ℝ) :
    spatialTaylorCoeff 2 0 f = fderiv ℝ (fderiv ℝ f) 0 horizontal horizontal / 2 := by
  simp [spatialTaylorCoeff, spatialSlots, iteratedFDeriv_two_apply, horizontal, div_eq_inv_mul]

private theorem spatial11 (f : Tangent → ℝ) :
    spatialTaylorCoeff 1 1 f = fderiv ℝ (fderiv ℝ f) 0 horizontal longitudinal := by
  simp [spatialTaylorCoeff, spatialSlots, iteratedFDeriv_two_apply, horizontal, longitudinal]

private theorem spatial02 (f : Tangent → ℝ) :
    spatialTaylorCoeff 0 2 f = fderiv ℝ (fderiv ℝ f) 0 longitudinal longitudinal / 2 := by
  simp [spatialTaylorCoeff, spatialSlots, iteratedFDeriv_two_apply, longitudinal, div_eq_inv_mul]

private theorem second_comp_flat {c : Tangent → ℝ} {ψ : Tangent → Tangent}
    {L : Tangent →L[ℝ] Tangent} (hc : ContDiffAt ℝ 2 c 0)
    (hc₁ : HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0)
    (hψ : ContDiffAt ℝ 2 ψ 0) (hψ₀ : ψ 0=0) (hψ₁ : HasFDerivAt ψ L 0) (u v : Tangent) :
    fderiv ℝ (fderiv ℝ (c ∘ ψ)) 0 u v = fderiv ℝ (fderiv ℝ c) 0 (L u) (L v) := by
  have hc' : ContDiffAt ℝ 2 c (ψ 0) := by rwa [hψ₀]
  have hcomp : ContDiffAt ℝ 2 (c ∘ ψ) 0 := hc'.comp 0 hψ
  have he : (fun a => fderiv ℝ (c ∘ ψ) a v) =ᶠ[𝓝 (0 : Tangent)]
      fun a => fderiv ℝ c (ψ a) (fderiv ℝ ψ a v) := by
    filter_upwards [hψ.continuousAt.eventually (hc'.eventually (by norm_num)),
      hψ.eventually (by norm_num)] with a hca hψa
    rw [fderiv_comp a (hca.differentiableAt (by norm_num)) (hψa.differentiableAt (by norm_num))]
    rfl
  have hdc := (hc'.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have hA := hdc.comp 0 hψ₁.differentiableAt
  have hB : DifferentiableAt ℝ (fun a => fderiv ℝ ψ a v) 0 :=
    ((hψ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl
  rw [← originalGauss_partial_fderiv _ _ _ _ hcomp, he.fderiv_eq,
    originalNormal_clm_apply_fderiv (fun a => fderiv ℝ c (ψ a))
      (fun a => fderiv ℝ ψ a v) 0 u hA hB]
  have hA' := (hdc.hasFDerivAt.comp 0 hψ₁).fderiv
  change fderiv ℝ (fun a => fderiv ℝ c (ψ a)) 0 = _ at hA'
  rw [hA', hψ₁.fderiv, hψ₀, hc₁.fderiv]
  simp only [ContinuousLinearMap.zero_apply, zero_add, ContinuousLinearMap.comp_apply]


theorem actual_collar_quadratic {c : Tangent → ℝ} {S : Seed}
    (hc : ContDiffAt ℝ 2 c 0) (hc₁ : HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0)
    (hzz : wideGraphZZ c=0) (hS : S.Smooth 2) (hS0 : S.Centered) :
    let R := wideGraphR c / 2
    let B := wideGraphB c
    let a := deriv S.a 0
    let d := S.d 0
    let v := deriv S.b 0
    spatialTaylorCoeff 2 0 (c ∘ tangentMap S)=longCoeff R B a v ∧
    spatialTaylorCoeff 1 1 (c ∘ tangentMap S)=mixedCoeff R B a d v ∧
    spatialTaylorCoeff 0 2 (c ∘ tangentMap S)=crossCoeff R B d := by
  dsimp only
  let H := fderiv ℝ (fderiv ℝ c) 0
  let a := deriv S.a 0
  let d := S.d 0
  let v := deriv S.b 0
  have hS1 := Seed.smooth_lower hS (by decide : 1≤2)
  have hH : collarMatrix S horizontal = a • horizontal+v • longitudinal := by
    rw [collarMatrix_apply hS1]
    ext i
    fin_cases i <;> simp [a,v,horizontal,longitudinal,Pi.single_apply]
  have hV : collarMatrix S longitudinal = d • horizontal+longitudinal := by
    rw [collarMatrix_apply hS1]
    ext i
    fin_cases i <;> simp [d,horizontal,longitudinal,Pi.single_apply]
  have hsym : H longitudinal horizontal = H horizontal longitudinal :=
    (hc.isSymmSndFDerivAt (by simp [minSmoothness])).eq longitudinal horizontal
  have hzero : H longitudinal longitudinal=0 := hzz
  have hchain := second_comp_flat hc hc₁ (tangentMap_smooth hS) (tangentMap_center hS0)
    (tangentMap_derivative hS1)
  rw [spatial20,spatial11,spatial02,hchain,hchain,hchain,hH,hV]
  change H (a • horizontal+v • longitudinal) (a • horizontal+v • longitudinal)/2 =
    longCoeff (H horizontal horizontal/2) (H horizontal longitudinal) a v ∧
    H (a • horizontal+v • longitudinal) (d • horizontal+longitudinal)=
      mixedCoeff (H horizontal horizontal/2) (H horizontal longitudinal) a d v ∧
    H (d • horizontal+longitudinal) (d • horizontal+longitudinal)/2=
      crossCoeff (H horizontal horizontal/2) (H horizontal longitudinal) d
  simp only [longCoeff,mixedCoeff,crossCoeff,map_add,map_smul,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,hsym,hzero]
  constructor
  · ring
  constructor <;> ring

end PaperI.CollarVolume
