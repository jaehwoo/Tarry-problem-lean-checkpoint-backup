import PaperILean.OriginalWideRibbonNativeDeterminant
import PaperILean.NullSliceParentFibers

/-! The uniform inverse-fiber bound is for the same native fixed seed map.
The nonzero physical full determinant implies the degree-D determinant is
nonzero, even when the derivative value constant remains in the full block. -/

noncomputable section
namespace PaperI.WideRibbon
open Filter Set
open ParentLift StrongAtlas StrongAtlasActualConstantColumn NullSlice
open DerivativeAtlasClosure (parentAtlas normalizationConstant)
open DerivativeAtlasGraphParameter (gPart)
open DifferentiationCoefficientChange (coefficientChangeEquiv)
open scoped Topology Matrix

def WideRegularPoint {k : ℕ} (m : ℕ) (F : CoefficientSpace k) : Prop :=
  ∃ c : Tangent → ℝ, ContDiffAt ℝ 2 c 0 ∧ c 0=0 ∧
    HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0 ∧ wideGraphZZ c=0 ∧
    (∀ᶠ v in 𝓝 (0:Tangent), originalNormalPhase F (m-1) ![c v,v 0,v 1]=0) ∧
    originalNormalPhase F m 0≠0

theorem base_wide_fixed_fibers {k : ℕ} (hD : 6≤k)
    (hCells : PublishedSemialgebraicCellDecomposition) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQQE : PublishedQuantitativeRealQE) :
    ∃ N : ℕ, ∀ (cs w H : ℝ) (a : SeedOrder k → ℤ) (t : ℝ) (V : Set (CoefficientSpace k)),
      let P := fixedWideSeedPolynomial cs w H a t
      let raw := baseAtlas k hD false (shearCoordinates P) (centeredGraphRoot k)
      (∀ F∈V, WideRegularPoint 2 F ∧ (fderiv ℝ raw F).det≠0) →
      ∀ y, (V ∩ raw ⁻¹' {y}).encard≤N := by
  obtain ⟨N,hN⟩ := baseParent_uniform_fibers hD hCells hHardt hQQE
  refine ⟨N,?_⟩
  intro cs w H a t V
  dsimp only
  let P := fixedWideSeedPolynomial cs w H a t
  let ψ := shearCoordinates P
  let E := rounded cs w H a (.inl ()) + t*w/H
  let Γ := centeredGraphRoot k
  intro hV
  obtain ⟨hψ0,hψ,hψ1⟩ := tag_shear_data (k:=k) (by omega) cs w H a t (2*k+1)
  have hψ' : ContDiffAt ℝ (2*k : ℕ) ψ 0 := hψ.of_le (by exact_mod_cast Nat.le_succ (2*k))
  apply hN false ψ Γ V hψ0 hψ'
  rintro _ ⟨F,hF,rfl⟩
  let u := coefficientsInDegree k F
  obtain ⟨⟨c,hc,hc0,hc1,hzz,hroot,hκ⟩,hRaw⟩ := hV F hF
  have hRoot : ∀ᶠ v in 𝓝 (0:Tangent), normalAtParameter k (u,v) 1 (c v)=0 := by
    filter_upwards [hroot] with v hv
    exact (baseParentParameters_phase k F v 1 (c v)).trans hv
  have hκ' : normalAtParameter k (u,0) 2 0=originalNormalPhase F 2 0 :=
    by simpa only [physical_origin_vector] using baseParentParameters_phase k F 0 2 0
  have hp := hκ' ▸ hκ
  have hZ : normalAtParameter k (u,0) 1 0=0 := by
    have ht := hRoot.self_of_nhds
    rwa [hc0] at ht
  obtain ⟨hΓ0,hΓ,hΓRoot⟩ := centeredGraphRoot_regular u hZ hp
  obtain ⟨_,hDiff,hDet⟩ := centeredDegree_atlas_signed hD false ψ (wideTangentShearEquiv E)
    hψ0 (wideTangentShearEquiv_clm E ▸ hψ1) hψ u c hc0 hc1 hRoot hp
  obtain ⟨ha,hb,hd⟩ := actual_wide_quadratic_readout hc hc1 hzz
    (hψ.of_le (by exact_mod_cast (show 2≤2*k+1 by omega))) hψ0 hψ1
  rw [ha,hb,hd,wideTangentShearEquiv_clm,wideTangentShear_det,one_pow,mul_one] at hDet
  have hFull := (fixed_wide_base_determinant hD cs w H a t F c hc hc0 hc1 hzz hroot hκ).2
  have hQuad : quadraticDet k hD false (wideGraphR c/2) (wideGraphB c+wideGraphR c*E)
      (wideGraphB c*E+(wideGraphR c/2)*E^2) ≠ 0 := by
    intro hz
    rw [hz,abs_zero] at hFull
    exact (mul_ne_zero (pow_ne_zero _ (abs_ne_zero.mpr hκ)) (abs_ne_zero.mpr hRaw)) hFull
  refine ⟨hΓ.of_le (by exact_mod_cast (show 2*k≤2*k+3 by omega)),hΓRoot,?_,
    hDiff.differentiableAt le_rfl,?_⟩
  · change normalAtParameter k (u,0) 2 (centeredGraphRoot k (u,0))≠0
    rwa [hΓ0]
  · intro hz
    rw [hz,mul_zero] at hDet
    exact hQuad hDet.symm

theorem lifted_wide_fixed_fibers {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r)
    (hord : k+2≤2*(k-r))
    (hCells : PublishedSemialgebraicCellDecomposition) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQQE : PublishedQuantitativeRealQE) :
    ∃ N : ℕ, ∀ (cs w H : ℝ) (a : SeedOrder k → ℤ) (t : ℝ) (V : Set (CoefficientSpace k)),
      let D := k-r
      let P := fixedWideSeedPolynomial cs w H a t
      let ψ := shearCoordinates P
      let Γ := centeredGraphRoot D
      let raw := parentAtlas k r hr (derivativeAtlas k r hrk hD false ψ Γ) (Γ ∘ graphParameters k r hrk) ψ
      (∀ F∈V, WideRegularPoint (r+2) F ∧ (fderiv ℝ raw F).det≠0) →
      ∀ y, (V ∩ raw ⁻¹' {y}).encard≤N := by
  obtain ⟨N,hN⟩ := liftedParent_uniform_fibers hr hrk hD false hCells hHardt hQQE
  refine ⟨N,?_⟩
  intro cs w H a t V
  dsimp only
  let D := k-r
  let P := fixedWideSeedPolynomial cs w H a t
  let ψ := shearCoordinates P
  let E := rounded cs w H a (.inl ()) + t*w/H
  let Γ := centeredGraphRoot D
  intro hV
  obtain ⟨hψ0,hψ,hψ1⟩ := tag_shear_data (k:=k) (by omega) cs w H a t (2*D+1)
  have hψ' : ContDiffAt ℝ (2*D : ℕ) ψ 0 := hψ.of_le (by exact_mod_cast Nat.le_succ (2*D))
  have hψ'' : ContDiffAt ℝ (k+2 : ℕ) ψ 0 := hψ'.of_le (by exact_mod_cast hord)
  refine hN ψ Γ V hψ0 hψ' hψ'' ?_ ?_ ?_
  · rintro _ ⟨F,hF,rfl⟩
    let G := gPart (coefficientChangeEquiv k r hr F)
    let GF := derivativeCoeffEquiv k r hrk G
    let u := dropConstant D GF
    obtain ⟨⟨c,hc,hc0,hc1,hzz,hroot,hκ⟩,hRaw⟩ := hV F hF
    have hroot' : ∀ᶠ v in 𝓝 (0:Tangent), originalNormalPhase F (r+1) ![c v,v 0,v 1]=0 := by
      have hs : r+2-1=r+1 := by omega
      rwa [hs] at hroot
    have hRoot : ∀ᶠ v in 𝓝 (0:Tangent), normalAtParameter D (u,v) 1 (c v)=0 := by
      filter_upwards [hroot'] with v hv
      exact (liftedParentParameters_phase k r hr hrk F v 1 (by decide) (c v)).trans hv
    have hκ' : normalAtParameter D (u,0) 2 0=originalNormalPhase F (r+2) 0 := by
      simpa only [physical_origin_vector] using liftedParentParameters_phase k r hr hrk F 0 2 (by decide) 0
    have hp := hκ' ▸ hκ
    have hZ : normalAtParameter D (u,0) 1 0=0 := by
      have ht := hRoot.self_of_nhds
      rwa [hc0] at ht
    obtain ⟨hΓ0,hΓ,hΓRoot⟩ := centeredGraphRoot_regular u hZ hp
    obtain ⟨_,hDiff,hDet⟩ := centeredDegree_atlas_signed hD false ψ (wideTangentShearEquiv E)
      hψ0 (wideTangentShearEquiv_clm E ▸ hψ1) hψ u c hc0 hc1 hRoot hp
    obtain ⟨ha,hb,hd⟩ := actual_wide_quadratic_readout hc hc1 hzz
      (hψ.of_le (by exact_mod_cast (show 2≤2*D+1 by omega))) hψ0 hψ1
    rw [ha,hb,hd,wideTangentShearEquiv_clm,wideTangentShear_det,one_pow,mul_one] at hDet
    have hFull := (fixed_wide_lifted_determinant hr hrk hD hord cs w H a t F c hc hc0 hc1 hzz hroot' hκ).2
    have hQuad : quadraticDet D hD false (wideGraphR c/2) (wideGraphB c+wideGraphR c*E)
        (wideGraphB c*E+(wideGraphR c/2)*E^2) ≠ 0 := by
      intro hz
      rw [hz,abs_zero,mul_zero] at hFull
      exact (mul_ne_zero (pow_ne_zero _ (abs_ne_zero.mpr hκ)) (abs_ne_zero.mpr hRaw)) hFull
    refine ⟨hΓ.of_le (by exact_mod_cast (show 2*D≤2*D+3 by omega)),hΓRoot,?_,
      hDiff.differentiableAt le_rfl,?_⟩
    · change normalAtParameter D (u,0) 2 (centeredGraphRoot D (u,0))≠0
      rwa [hΓ0]
    · intro hz
      rw [hz,mul_zero] at hDet
      exact hQuad hDet.symm
  · intro F hF
    let G := gPart (coefficientChangeEquiv k r hr F)
    let a := dropConstant D (derivativeCoeffEquiv k r hrk G)
    obtain ⟨⟨c,_,hc0,_,_,hroot,hκ⟩,_⟩ := hV F hF
    have hr' : r+2-1=r+1 := by omega
    have hRoot : normalAtParameter D (a,0) 1 0=0 := by
      rw [show normalAtParameter D (a,0) 1 0 = originalNormalPhase F (r+1) 0 by
        simpa only [physical_origin_vector] using liftedParentParameters_phase k r hr hrk F 0 1 (by decide) 0]
      have h0 := hroot.self_of_nhds
      rwa [hc0,hr',physical_origin_vector] at h0
    have hp : normalAtParameter D (a,0) 2 0≠0 := by
      rw [show normalAtParameter D (a,0) 2 0 = originalNormalPhase F (r+2) 0 by
        simpa only [physical_origin_vector] using liftedParentParameters_phase k r hr hrk F 0 2 (by decide) 0]
      exact hκ
    have hGamma := (centeredGraphRoot_regular a hRoot hp).2.1
    have hC : ContDiffAt ℝ (k+2 : ℕ) (centeredGraphRoot D) ((graphParameters k r hrk) (G,0)) :=
      hGamma.of_le (by exact_mod_cast (hord.trans (show 2*(k-r)≤2*(k-r)+3 by omega)))
    exact hC.comp (G,0) (graphParameters k r hrk).contDiff.contDiffAt
  · intro F hF
    obtain ⟨⟨c,hc,hc0,hc1,hzz,hroot,hκ⟩,hRaw⟩ := hV F hF
    have hr' : r+2-1=r+1 := by omega
    rw [hr'] at hroot
    have h := (fixed_wide_lifted_determinant hr hrk hD hord cs w H a t F c hc hc0 hc1 hzz hroot hκ).1
    refine ⟨h,?_⟩
    rw [coordinateJacobian_eq_toMatrix _ _ (h.differentiableAt le_rfl),LinearMap.det_toMatrix']
    exact hRaw

end PaperI.WideRibbon
