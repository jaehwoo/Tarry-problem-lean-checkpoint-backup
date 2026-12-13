import PaperILean.StrongAtlasExternalCharacter
import PaperILean.OriginalNormalJetCalculus

/-! The quadratic Taylor readout under the actual fixed seed for I2542. -/

namespace PaperI.WideRibbon

open Filter PaperI.StrongAtlas PaperI.StrongAtlasActualConstantColumn
open scoped Topology
noncomputable section

private abbrev horizontal : Tangent := Pi.single 0 1
private abbrev longitudinal : Tangent := Pi.single 1 1

def wideTangentShear (E : ℝ) : Tangent →L[ℝ] Tangent :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0 + E • ContinuousLinearMap.proj 1,
    ContinuousLinearMap.proj 1]

private theorem wideTangentShear_apply (E : ℝ) (u : Tangent) :
    wideTangentShear E u = ![u 0+E*u 1,u 1] := by
  ext i
  fin_cases i <;> rfl

private theorem wideTangentShear_horizontal (E : ℝ) :
    wideTangentShear E horizontal = horizontal := by
  rw [wideTangentShear_apply]
  ext i
  fin_cases i <;> simp [horizontal, Pi.single_apply]

private theorem wideTangentShear_longitudinal (E : ℝ) :
    wideTangentShear E longitudinal = E • horizontal + longitudinal := by
  rw [wideTangentShear_apply]
  ext i
  fin_cases i <;> simp [horizontal, longitudinal, Pi.single_apply]

theorem wideTangentShear_det (E : ℝ) :
    (tangentialMatrix (wideTangentShear E)).det = 1 := by
  rw [Matrix.det_fin_two]
  simp [tangentialMatrix, wideTangentShear_apply, Pi.single_apply]

private theorem wideTangentShear_cancel (E : ℝ) (u : Tangent) :
    wideTangentShear (-E) (wideTangentShear E u) = u := by
  rw [wideTangentShear_apply, wideTangentShear_apply]
  ext i
  fin_cases i <;> simp

def wideTangentShearEquiv (E : ℝ) : Tangent ≃L[ℝ] Tangent where
  toLinearEquiv :=
    { toFun := wideTangentShear E
      invFun := wideTangentShear (-E)
      map_add' := (wideTangentShear E).map_add
      map_smul' := (wideTangentShear E).map_smul
      left_inv := wideTangentShear_cancel E
      right_inv := fun u => by simpa only [neg_neg] using wideTangentShear_cancel (-E) u }
  continuous_toFun := (wideTangentShear E).continuous
  continuous_invFun := (wideTangentShear (-E)).continuous

@[simp] theorem wideTangentShearEquiv_clm (E : ℝ) :
    (wideTangentShearEquiv E : Tangent →L[ℝ] Tangent) = wideTangentShear E := rfl

def wideActualShear (e : ℝ → ℝ) (u : Tangent) : Tangent := ![u 0+e (u 1),u 1]

theorem wideActualShear_center {e : ℝ → ℝ} (he : e 0=0) :
    wideActualShear e 0 = 0 := by
  ext i
  fin_cases i <;> simp [wideActualShear,he]

theorem wideActualShear_contDiffAt {n : WithTop ℕ∞} {e : ℝ → ℝ} (he : ContDiffAt ℝ n e 0) :
    ContDiffAt ℝ n (wideActualShear e) 0 := by
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact (contDiff_apply ℝ ℝ 0).contDiffAt.add
      (he.comp 0 (contDiff_apply ℝ ℝ 1).contDiffAt)
  · exact (contDiff_apply ℝ ℝ 1).contDiffAt

theorem wideActualShear_hasFDerivAt {e : ℝ → ℝ} {E : ℝ} (he : HasDerivAt e E 0) :
    HasFDerivAt (wideActualShear e) (wideTangentShear E) 0 := by
  apply hasFDerivAt_pi'.mpr
  intro i
  fin_cases i
  · have h0 : HasFDerivAt e (E • (1 : ℝ →L[ℝ] ℝ)) 0 := by
      convert he.hasFDerivAt using 1
      ext
      simp [mul_comm]
    have hp : HasFDerivAt (fun u : Tangent => u 1)
        (ContinuousLinearMap.proj (1 : Fin 2) : Tangent →L[ℝ] ℝ) 0 :=
      hasFDerivAt_apply (1 : Fin 2) (0 : Tangent)
    have h1 := h0.comp (0 : Tangent) hp
    have hE : (E • (1 : ℝ →L[ℝ] ℝ)).comp
        (ContinuousLinearMap.proj (1 : Fin 2) : Tangent →L[ℝ] ℝ) =
        E • (ContinuousLinearMap.proj (1 : Fin 2) : Tangent →L[ℝ] ℝ) := by
      ext u
      simp
    rw [hE] at h1
    exact (hasFDerivAt_apply (0 : Fin 2) (0 : Tangent)).add h1
  · exact hasFDerivAt_apply (1 : Fin 2) (0 : Tangent)

def wideGraphR (c : Tangent → ℝ) : ℝ := fderiv ℝ (fderiv ℝ c) 0 horizontal horizontal
def wideGraphB (c : Tangent → ℝ) : ℝ := fderiv ℝ (fderiv ℝ c) 0 horizontal longitudinal
def wideGraphZZ (c : Tangent → ℝ) : ℝ := fderiv ℝ (fderiv ℝ c) 0 longitudinal longitudinal

private theorem spatial20 (f : Tangent → ℝ) :
    spatialTaylorCoeff 2 0 f = fderiv ℝ (fderiv ℝ f) 0 horizontal horizontal / 2 := by
  simp [spatialTaylorCoeff, spatialSlots, iteratedFDeriv_two_apply, horizontal, div_eq_inv_mul]

private theorem spatial11 (f : Tangent → ℝ) :
    spatialTaylorCoeff 1 1 f = fderiv ℝ (fderiv ℝ f) 0 horizontal longitudinal := by
  simp [spatialTaylorCoeff, spatialSlots, iteratedFDeriv_two_apply, horizontal, longitudinal]

private theorem spatial02 (f : Tangent → ℝ) :
    spatialTaylorCoeff 0 2 f = fderiv ℝ (fderiv ℝ f) 0 longitudinal longitudinal / 2 := by
  simp [spatialTaylorCoeff, spatialSlots, iteratedFDeriv_two_apply, longitudinal, div_eq_inv_mul]

theorem wideGraphZZ_of_taylor_zero {c : Tangent → ℝ} (h : spatialTaylorCoeff 0 2 c = 0) :
    wideGraphZZ c = 0 := by
  rw [spatial02] at h
  unfold wideGraphZZ
  linarith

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

/-- The actual graph germ has the manuscript's three quadratic readouts.
The higher seed derivatives are unrestricted. -/
theorem actual_wide_quadratic_readout {c : Tangent → ℝ} {ψ : Tangent → Tangent} {E : ℝ}
    (hc : ContDiffAt ℝ 2 c 0) (hc₁ : HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0)
    (hzz : wideGraphZZ c = 0)
    (hψ : ContDiffAt ℝ 2 ψ 0) (hψ₀ : ψ 0=0)
    (hψ₁ : HasFDerivAt ψ (wideTangentShear E) 0) :
    spatialTaylorCoeff 2 0 (c ∘ ψ) = wideGraphR c / 2 ∧
    spatialTaylorCoeff 1 1 (c ∘ ψ) = wideGraphB c + wideGraphR c * E ∧
    spatialTaylorCoeff 0 2 (c ∘ ψ) = wideGraphB c * E + (wideGraphR c/2)*E^2 := by
  let A := fderiv ℝ (fderiv ℝ c) 0
  have hsym : A longitudinal horizontal = A horizontal longitudinal :=
    (hc.isSymmSndFDerivAt (by simp [minSmoothness])).eq longitudinal horizontal
  have hZ : A longitudinal longitudinal = 0 := hzz
  refine ⟨?_,?_,?_⟩
  · rw [spatial20, second_comp_flat hc hc₁ hψ hψ₀ hψ₁,
      wideTangentShear_horizontal]
    rfl
  · rw [spatial11, second_comp_flat hc hc₁ hψ hψ₀ hψ₁,
      wideTangentShear_horizontal, wideTangentShear_longitudinal]
    change A horizontal (E • horizontal + longitudinal) =
      A horizontal longitudinal + A horizontal horizontal * E
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  · rw [spatial02, second_comp_flat hc hc₁ hψ hψ₀ hψ₁,
      wideTangentShear_longitudinal]
    change A (E • horizontal + longitudinal) (E • horizontal + longitudinal) / 2 =
      A horizontal longitudinal * E + (A horizontal horizontal/2)*E^2
    simp only [map_add, map_smul, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.add_apply, smul_eq_mul, hsym, hZ]
    ring

end
end PaperI.WideRibbon
