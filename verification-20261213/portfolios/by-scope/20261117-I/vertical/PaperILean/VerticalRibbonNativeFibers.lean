import PaperILean.VerticalRibbonNativeDeterminant
import PaperILean.OriginalWideRibbonNativeFibers
import PaperILean.NullSliceParentFibers

/-! The uniform inverse-fiber bound is for the same native fixed seed map.
The nonzero physical full determinant implies the degree-D determinant is
nonzero, even when the derivative value constant remains in the full block. -/

noncomputable section
namespace PaperI.VerticalRibbon
open Filter Set WideRibbon DeterminantChartDichotomy
open ParentLift StrongAtlas StrongAtlasActualConstantColumn NullSlice
open DerivativeAtlasClosure (parentAtlas normalizationConstant)
open DerivativeAtlasGraphParameter (gPart)
open DifferentiationCoefficientChange (coefficientChangeEquiv)
open scoped Topology Matrix

theorem base_vertical_fixed_fibers {k J : ℕ} (hD : 6≤k) (w : Bool) (hJ : 1≤J)
    (hCells : PublishedSemialgebraicCellDecomposition) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQQE : PublishedQuantitativeRealQE) :
    ∃ N : ℕ, ∀ (cs W L : ℝ) (a : SeedOrder J → ℤ) (t : ℝ) (V : Set (CoefficientSpace k)),
      let P := fixedWideSeedPolynomial cs W L a t
      let raw := baseAtlas k hD w (verticalCoordinates P) (centeredGraphRoot k)
      (∀ F∈V, WideRegularPoint 2 F ∧ (fderiv ℝ raw F).det≠0) →
      ∀ y, (V ∩ raw ⁻¹' {y}).encard≤N := by
  obtain ⟨N,hN⟩ := baseParent_uniform_fibers hD hCells hHardt hQQE
  refine ⟨N,?_⟩
  intro cs W L a t V
  dsimp only
  let P := fixedWideSeedPolynomial cs W L a t
  let ψ := verticalCoordinates P
  let E := rounded cs W L a (.inl ()) + t*W/L
  let Γ := centeredGraphRoot k
  intro hV
  obtain ⟨hψ0,hψ,hψ1⟩ := vertical_tag_shear_data hJ cs W L a t (2*k+1)
  have hψ' : ContDiffAt ℝ (2*k : ℕ) ψ 0 := hψ.of_le (by exact_mod_cast Nat.le_succ (2*k))
  apply hN w ψ Γ V hψ0 hψ'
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
  obtain ⟨_,hDiff,hDet⟩ := centeredDegree_atlas_signed hD w ψ (verticalTangentEquiv E)
    hψ0 hψ1 hψ u c hc0 hc1 hRoot hp
  obtain ⟨ha,hb,hd⟩ := vertical_tag_quadratic hJ cs W L a t c hc hc1 hzz
  rw [ha,hb,hd,verticalTangentEquiv_det] at hDet
  have hFull := (fixed_vertical_base_determinant hD w hJ cs W L a t F c hc hc0 hc1 hzz hroot hκ).2
  have hQuad : quadraticDet k hD w (longA (wideGraphB c) (wideGraphR c) E)
      (longMixed (wideGraphB c) (wideGraphR c) E) (longC (wideGraphR c)) ≠ 0 := by
    intro hz
    rw [hz,abs_zero] at hFull
    exact (mul_ne_zero (pow_ne_zero _ (abs_ne_zero.mpr hκ)) (abs_ne_zero.mpr hRaw)) hFull
  refine ⟨hΓ.of_le (by exact_mod_cast (show 2*k≤2*k+3 by omega)),hΓRoot,?_,
    hDiff.differentiableAt le_rfl,?_⟩
  · change normalAtParameter k (u,0) 2 (centeredGraphRoot k (u,0))≠0
    rwa [hΓ0]
  · intro hz
    rw [hz,mul_zero] at hDet
    exact (mul_ne_zero hQuad (pow_ne_zero _ (by norm_num))) hDet.symm

theorem lifted_vertical_fixed_fibers {k r J : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r)
    (hord : k+2≤2*(k-r)) (w : Bool) (hJ : 1≤J)
    (hCells : PublishedSemialgebraicCellDecomposition) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQQE : PublishedQuantitativeRealQE) :
    ∃ N : ℕ, ∀ (cs W L : ℝ) (a : SeedOrder J → ℤ) (t : ℝ) (V : Set (CoefficientSpace k)),
      let D := k-r
      let P := fixedWideSeedPolynomial cs W L a t
      let ψ := verticalCoordinates P
      let Γ := centeredGraphRoot D
      let raw := parentAtlas k r hr (derivativeAtlas k r hrk hD w ψ Γ) (Γ ∘ graphParameters k r hrk) ψ
      (∀ F∈V, WideRegularPoint (r+2) F ∧ (fderiv ℝ raw F).det≠0) →
      ∀ y, (V ∩ raw ⁻¹' {y}).encard≤N := by
  obtain ⟨N,hN⟩ := liftedParent_uniform_fibers hr hrk hD w hCells hHardt hQQE
  refine ⟨N,?_⟩
  intro cs W L a t V
  dsimp only
  let D := k-r
  let P := fixedWideSeedPolynomial cs W L a t
  let ψ := verticalCoordinates P
  let E := rounded cs W L a (.inl ()) + t*W/L
  let Γ := centeredGraphRoot D
  intro hV
  obtain ⟨hψ0,hψ,hψ1⟩ := vertical_tag_shear_data hJ cs W L a t (2*D+1)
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
    obtain ⟨_,hDiff,hDet⟩ := centeredDegree_atlas_signed hD w ψ (verticalTangentEquiv E)
      hψ0 hψ1 hψ u c hc0 hc1 hRoot hp
    obtain ⟨ha,hb,hd⟩ := vertical_tag_quadratic hJ cs W L a t c hc hc1 hzz
    rw [ha,hb,hd,verticalTangentEquiv_det] at hDet
    have hFull := (fixed_vertical_lifted_determinant hr hrk hD hord w hJ cs W L a t F c hc hc0 hc1 hzz hroot' hκ).2
    have hQuad : quadraticDet D hD w (longA (wideGraphB c) (wideGraphR c) E)
        (longMixed (wideGraphB c) (wideGraphR c) E) (longC (wideGraphR c)) ≠ 0 := by
      intro hz
      rw [hz,abs_zero,mul_zero] at hFull
      exact (mul_ne_zero (pow_ne_zero _ (abs_ne_zero.mpr hκ)) (abs_ne_zero.mpr hRaw)) hFull
    refine ⟨hΓ.of_le (by exact_mod_cast (show 2*D≤2*D+3 by omega)),hΓRoot,?_,
      hDiff.differentiableAt le_rfl,?_⟩
    · change normalAtParameter D (u,0) 2 (centeredGraphRoot D (u,0))≠0
      rwa [hΓ0]
    · intro hz
      rw [hz,mul_zero] at hDet
      exact (mul_ne_zero hQuad (pow_ne_zero _ (by norm_num))) hDet.symm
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
    have h := (fixed_vertical_lifted_determinant hr hrk hD hord w hJ cs W L a t F c hc hc0 hc1 hzz hroot hκ).1
    refine ⟨h,?_⟩
    rw [coordinateJacobian_eq_toMatrix _ _ (h.differentiableAt le_rfl),LinearMap.det_toMatrix']
    exact hRaw

end PaperI.VerticalRibbon
