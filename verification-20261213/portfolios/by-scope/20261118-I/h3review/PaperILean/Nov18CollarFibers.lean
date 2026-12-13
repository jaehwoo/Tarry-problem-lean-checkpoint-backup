import PaperILean.OriginalWideRibbonNativeFibers

noncomputable section
namespace PaperI.CollarH3

open Filter Set WideRibbon ParentLift StrongAtlas StrongAtlasActualConstantColumn NullSlice
open DerivativeAtlasClosure (parentAtlas normalizationConstant coordinateJacobian)
open DerivativeAtlasGraphParameter (gPart)
open DifferentiationCoefficientChange (coefficientChangeEquiv)
open scoped Topology Matrix

private theorem regular_degree {D : ℕ} (hD : 6≤D) (w : Bool)
    (ψ : Tangent → Tangent) (M : Tangent ≃L[ℝ] Tangent)
    (h0 : ψ 0=0) (h1 : HasFDerivAt ψ (M : Tangent →L[ℝ] Tangent) 0)
    (hs : ContDiffAt ℝ (2*D+1 : ℕ) ψ 0) (u : NonconstantCoefficients D)
    (c : Tangent → ℝ) (hc : c 0=0) (hd : HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0)
    (hroot : ∀ᶠ v in 𝓝 (0:Tangent), normalAtParameter D (u,v) 1 (c v)=0)
    (hp : normalAtParameter D (u,0) 2 0 ≠ 0)
    (hq : quadraticDet D hD w (spatialTaylorCoeff 2 0 (c ∘ ψ)) (spatialTaylorCoeff 1 1 (c ∘ ψ))
      (spatialTaylorCoeff 0 2 (c ∘ ψ)) ≠ 0) :
    StrongAtlasRegularOn D hD w ψ (centeredGraphRoot D) {u} := by
  intro a ha
  have he : a=u := Set.mem_singleton_iff.mp ha
  subst a
  have hz := hroot.self_of_nhds
  rw [hc] at hz
  obtain ⟨hΓ0,hΓ,hΓroot⟩ := centeredGraphRoot_regular u hz hp
  obtain ⟨_,hDiff,hDet⟩ := centeredDegree_atlas_signed hD w ψ M h0 h1 hs u c hc hd hroot hp
  refine ⟨hΓ.of_le (by exact_mod_cast (show 2*D ≤ 2*D+3 by omega)),hΓroot,?_,
    hDiff.differentiableAt le_rfl,?_⟩
  · change normalAtParameter D (u,0) 2 (centeredGraphRoot D (u,0)) ≠ 0
    rwa [hΓ0]
  · intro hzero
    rw [hzero,mul_zero] at hDet
    exact (mul_ne_zero hq (pow_ne_zero _ (tangent_det_nonzero M))) hDet.symm

private theorem jacobian_ne {k : ℕ} {T : CoefficientSpace k → CoefficientSpace k}
    {F : CoefficientSpace k} (hs : ContDiffAt ℝ 1 T F) (hd : (fderiv ℝ T F).det ≠ 0) :
    (coordinateJacobian T F).det ≠ 0 := by
  rw [coordinateJacobian_eq_toMatrix _ _ (hs.differentiableAt le_rfl),LinearMap.det_toMatrix']
  exact hd

/-- The bound precedes the centered chart and its entire external jet. -/
theorem base_fixed_fibers {k : ℕ} (hD : 6≤k) (w : Bool)
    (hCells : PublishedSemialgebraicCellDecomposition) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedQuantitativeRealQE) :
    ∃ N : ℕ, ∀ (ψ : Tangent → Tangent) (M : Tangent ≃L[ℝ] Tangent) (V : Set (CoefficientSpace k)),
      let raw := baseAtlas k hD w ψ (centeredGraphRoot k)
      ψ 0=0 → HasFDerivAt ψ (M : Tangent →L[ℝ] Tangent) 0 → ContDiffAt ℝ (2*k+1 : ℕ) ψ 0 →
      (∀ F∈V, WideRegularPoint 2 F ∧ (fderiv ℝ raw F).det≠0) →
      ∀ y, (V ∩ raw ⁻¹' {y}).encard≤N := by
  obtain ⟨N,hN⟩ := baseParent_uniform_fibers hD hCells hHardt hQE
  refine ⟨N,?_⟩
  intro ψ M V
  dsimp only
  intro h0 h1 hs hV
  apply hN w ψ (centeredGraphRoot k) V h0 (hs.of_le (by exact_mod_cast Nat.le_succ (2*k)))
  rintro _ ⟨F,hF,rfl⟩
  let u := coefficientsInDegree k F
  obtain ⟨⟨c,_,hc,hd,_,hroot,hκ⟩,hn⟩ := hV F hF
  have hR : ∀ᶠ v in 𝓝 (0:Tangent), normalAtParameter k (u,v) 1 (c v)=0 := by
    filter_upwards [hroot] with v hv
    exact (baseParentParameters_phase k F v 1 (c v)).trans hv
  have hp : normalAtParameter k (u,0) 2 0≠0 := by
    rwa [show normalAtParameter k (u,0) 2 0 = originalNormalPhase F 2 0 by
      simpa only [physical_origin_vector] using baseParentParameters_phase k F 0 2 0]
  obtain ⟨hraw,hfull⟩ := centeredBase_atlas_signed hD w F c ψ M hc hd hroot hκ h0 h1 hs
  have hneq := mul_ne_zero (pow_ne_zero ((k-2)^2+2) (neg_ne_zero.mpr hκ)) (jacobian_ne hraw hn)
  rw [hfull] at hneq
  exact regular_degree hD w ψ M h0 h1 hs u c hc hd hR hp
    (left_ne_zero_of_mul hneq) u (Set.mem_singleton u)

/-- In the lifted parent the derivative value constant is recovered before the
affine lower triangle. The uniform bound holds for both off-diagonal entries
of the original tangent matrix. -/
theorem lifted_fixed_fibers {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r)
    (hord : k+2≤2*(k-r)) (w : Bool)
    (hCells : PublishedSemialgebraicCellDecomposition) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedQuantitativeRealQE) :
    ∃ N : ℕ, ∀ (ψ : Tangent → Tangent) (M : Tangent ≃L[ℝ] Tangent) (V : Set (CoefficientSpace k)),
      let D := k-r
      let Γ := centeredGraphRoot D
      let raw := parentAtlas k r hr (derivativeAtlas k r hrk hD w ψ Γ) (Γ ∘ graphParameters k r hrk) ψ
      ψ 0=0 → HasFDerivAt ψ (M : Tangent →L[ℝ] Tangent) 0 → ContDiffAt ℝ (2*D+1 : ℕ) ψ 0 →
      (∀ F∈V, WideRegularPoint (r+2) F ∧ (fderiv ℝ raw F).det≠0) →
      ∀ y, (V ∩ raw ⁻¹' {y}).encard≤N := by
  obtain ⟨N,hN⟩ := liftedParent_uniform_fibers hr hrk hD w hCells hHardt hQE
  refine ⟨N,?_⟩
  intro ψ M V
  dsimp only
  intro h0 h1 hs hV
  let D := k-r
  have hs' : ContDiffAt ℝ (2*D : ℕ) ψ 0 := hs.of_le (by exact_mod_cast Nat.le_succ (2*D))
  refine hN ψ (centeredGraphRoot D) V h0 hs' (hs'.of_le (by exact_mod_cast hord)) ?_ ?_ ?_
  · rintro _ ⟨F,hF,rfl⟩
    let G := gPart (coefficientChangeEquiv k r hr F)
    let u := dropConstant D (derivativeCoeffEquiv k r hrk G)
    obtain ⟨⟨c,_,hc,hd,_,hroot,hκ⟩,hn⟩ := hV F hF
    rw [show r+2-1=r+1 by omega] at hroot
    have hR : ∀ᶠ v in 𝓝 (0:Tangent), normalAtParameter D (u,v) 1 (c v)=0 := by
      filter_upwards [hroot] with v hv
      exact (liftedParentParameters_phase k r hr hrk F v 1 (by decide) (c v)).trans hv
    have hp : normalAtParameter D (u,0) 2 0≠0 := by
      rwa [show normalAtParameter D (u,0) 2 0 = originalNormalPhase F (r+2) 0 by
        simpa only [physical_origin_vector] using liftedParentParameters_phase k r hr hrk F 0 2 (by decide) 0]
    obtain ⟨hraw,hfull⟩ := centeredLifted_atlas_signed hr hrk hD hord w F c ψ M hc hd hroot hκ h0 h1 hs
    have hneq := mul_ne_zero (pow_ne_zero ((D-2)^2+2) (neg_ne_zero.mpr hκ)) (jacobian_ne hraw hn)
    rw [hfull] at hneq
    exact regular_degree hD w ψ M h0 h1 hs u c hc hd hR hp
      (right_ne_zero_of_mul (left_ne_zero_of_mul hneq)) u (Set.mem_singleton u)
  · intro F hF
    let G := gPart (coefficientChangeEquiv k r hr F)
    let u := dropConstant D (derivativeCoeffEquiv k r hrk G)
    obtain ⟨⟨c,_,hc,_,_,hroot,hκ⟩,_⟩ := hV F hF
    have hRoot : normalAtParameter D (u,0) 1 0=0 := by
      rw [show normalAtParameter D (u,0) 1 0 = originalNormalPhase F (r+1) 0 by
        simpa only [physical_origin_vector] using liftedParentParameters_phase k r hr hrk F 0 1 (by decide) 0]
      have hcenter := hroot.self_of_nhds
      rwa [hc,show r+2-1=r+1 by omega,physical_origin_vector] at hcenter
    have hp : normalAtParameter D (u,0) 2 0≠0 := by
      rwa [show normalAtParameter D (u,0) 2 0 = originalNormalPhase F (r+2) 0 by
        simpa only [physical_origin_vector] using liftedParentParameters_phase k r hr hrk F 0 2 (by decide) 0]
    have hΓ := (centeredGraphRoot_regular u hRoot hp).2.1
    have hC : ContDiffAt ℝ (k+2 : ℕ) (centeredGraphRoot D) ((graphParameters k r hrk) (G,0)) :=
      hΓ.of_le (by exact_mod_cast (hord.trans (show 2*(k-r)≤2*(k-r)+3 by omega)))
    exact hC.comp (G,0) (graphParameters k r hrk).contDiff.contDiffAt
  · intro F hF
    obtain ⟨⟨c,_,hc,hd,_,hroot,hκ⟩,hn⟩ := hV F hF
    rw [show r+2-1=r+1 by omega] at hroot
    have h := (centeredLifted_atlas_signed hr hrk hD hord w F c ψ M hc hd hroot hκ h0 h1 hs).1
    exact ⟨h,jacobian_ne h hn⟩

end PaperI.CollarH3
