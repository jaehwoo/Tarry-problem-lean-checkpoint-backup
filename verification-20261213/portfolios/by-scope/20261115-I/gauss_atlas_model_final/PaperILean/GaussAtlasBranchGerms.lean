import PaperILean.GaussAtlasRootSelection
import PaperILean.GaussAtlasModelData

/-! The nearest-zero common comparison branches have exactly the same
model coefficient derivative as any selected true local model branches. -/

noncomputable section
namespace PaperI.GaussAtlas

open Filter StrongAtlas StrongAtlasActualConstantColumn
open scoped Topology

private theorem fullGauss_spatialTaylor_congr {i j : ℕ} {f g : Tangent → ℝ}
    (h : f =ᶠ[𝓝 (0:Tangent)] g) : spatialTaylorCoeff i j f = spatialTaylorCoeff i j g := by
  have h' : f =ᶠ[𝓝[Set.univ] (0:Tangent)] g := by simpa using h
  have he := h'.iteratedFDerivWithin_eq (𝕜 := ℝ) h.eq_of_nhds (i+j)
  rw [iteratedFDerivWithin_univ,iteratedFDerivWithin_univ] at he
  rw [spatialTaylorCoeff,spatialTaylorCoeff,he]

private theorem joint_eventually_fixedFiber {E : Type} [TopologicalSpace E]
    {F : E} {p : E × Tangent → Prop} (h : ∀ᶠ q in 𝓝 (F,(0:Tangent)), p q) :
    ∀ᶠ Q in 𝓝 F, ∀ᶠ u in 𝓝 (0:Tangent), p (Q,u) := by
  rw [nhds_prod_eq] at h
  obtain ⟨pa,hpa,pb,hpb,h⟩ := eventually_prod_iff.mp h
  exact hpa.mono fun Q hQ => hpb.mono fun u hu => h hQ hu

theorem fullGaussAtlas_row_branch_germs {k m : ℕ} (w : Bool) (C C' Y Y' : FullCoefficients k × Tangent → ℝ)
    (F : FullCoefficients k) (ψ : Tangent → Tangent) (G : Tangent →L[ℝ] Tangent)
    (hψ : ContDiffAt ℝ 1 ψ 0) (hψ0 : ψ 0=0) (hY' : ContDiffAt ℝ 1 Y' (F,0)) (hY0 : Y' (F,0)=0)
    (hc : C =ᶠ[𝓝 (F,(0:Tangent))] C') (hy : Y =ᶠ[𝓝 (F,(0:Tangent))] Y') (a : Rows k) :
    (fun P => fullGaussAtlas k m w C Y ψ G P a) =ᶠ[𝓝 F]
      fun P => fullGaussAtlas k m w C' Y' ψ G P a := by
  have hCont : ContinuousAt (fun q : FullCoefficients k × Tangent => (q.1,ψ q.2)) (F,0) :=
    continuousAt_fst.prodMk (hψ.comp (F,(0:Tangent)) contDiffAt_snd).continuousAt
  have hIn : Tendsto (fun q : FullCoefficients k × Tangent => (q.1,ψ q.2)) (𝓝 (F,0)) (𝓝 (F,0)) := by
    simpa only [ContinuousAt,hψ0] using hCont
  have hV : ContinuousAt (fun q : FullCoefficients k × Tangent => sectionGaussY Y' q.1 (ψ q.2)) (F,0) := by
    have hY : ContDiffAt ℝ 1 Y' (F,ψ 0) := by rwa [hψ0]
    exact (sectionGaussY_joint_contDiffAt Y' ψ F hψ hY).continuousAt
  have hV0 : sectionGaussY Y' F (ψ 0)=0 := by
    rw [hψ0]
    ext i
    fin_cases i <;> simp [sectionGaussY,hY0]
  have hv : Tendsto (fun q : FullCoefficients k × Tangent => (q.1,sectionGaussY Y' q.1 (ψ q.2)))
      (𝓝 (F,0)) (𝓝 (F,0)) := by
    simpa only [ContinuousAt,hV0] using (continuousAt_fst.prodMk hV :
      ContinuousAt (fun q : FullCoefficients k × Tangent => (q.1,sectionGaussY Y' q.1 (ψ q.2))) (F,0))
  have hG : Tendsto (fun q : FullCoefficients k × Tangent => (q.1,G q.2))
      (𝓝 (F,0)) (𝓝 (F,0)) := by
    have h : ContinuousAt (fun q : FullCoefficients k × Tangent => (q.1,G q.2)) (F,0) :=
      continuousAt_fst.prodMk (G.continuous.continuousAt.comp continuousAt_snd)
    simpa only [ContinuousAt,G.map_zero] using h
  have he : rowGerm m C Y ψ G a =ᶠ[𝓝 (F,(0:Tangent))] rowGerm m C' Y' ψ G a := by
    by_cases ha : a.1.val=m-1
    · simp only [rowGerm,if_pos ha,graphInReference]
      exact hG.eventually hc
    · filter_upwards [hIn.eventually hy,hv.eventually hc] with q hq hvq
      simp only [rowGerm,if_neg ha,gaussScalarInSeed,sectionGaussY,hq] at *
      unfold physicalScalar graphPhysicalPoint
      rw [hvq]
  filter_upwards [joint_eventually_fixedFiber (show ∀ᶠ q in 𝓝 (F,(0:Tangent)), _ from he)] with P hP
  exact fullGauss_spatialTaylor_congr hP

theorem fullGaussJacobian_branch_germs {k m : ℕ} (w : Bool) (C C' Y Y' : FullCoefficients k × Tangent → ℝ)
    (F : FullCoefficients k) (ψ : Tangent → Tangent) (G : Tangent ≃L[ℝ] Tangent)
    (hψ : ContDiffAt ℝ 1 ψ 0) (hψ0 : ψ 0=0) (hY' : ContDiffAt ℝ 1 Y' (F,0)) (hY0 : Y' (F,0)=0)
    (hc : C =ᶠ[𝓝 (F,(0:Tangent))] C') (hy : Y =ᶠ[𝓝 (F,(0:Tangent))] Y') :
    fullGaussJacobian k m w C Y ψ G F = fullGaussJacobian k m w C' Y' ψ G F := by
  ext a c
  unfold fullGaussJacobian
  rw [(fullGaussAtlas_row_branch_germs w C C' Y Y' F ψ G hψ hψ0 hY' hY0 hc hy a).fderiv_eq]

end PaperI.GaussAtlas
