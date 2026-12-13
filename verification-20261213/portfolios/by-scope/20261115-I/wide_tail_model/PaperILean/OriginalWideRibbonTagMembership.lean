import PaperILean.OriginalWideRibbonCutoffs
import PaperILean.OriginalWideRibbonFixedTags

/-! Every selected regular endpoint belongs to a literal positive-Jacobian
domain, with the same sampled seed used for its determinant and widths. -/

noncomputable section
namespace PaperI.WideRibbon
open Set Filter NullSlice OrderMSlice OrderMIncidence MvPolynomial
open StrongAtlas StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open ParentLift DerivativeAtlasClosure
open scoped Topology Matrix

theorem base_wide_tag_mem {k : ℕ} (hD : 6≤k) (hm : 2≤2) (hk' : 2+1≤k) (hk : 2+2≤k)
    (T : WideTagContext k 2 hm hk) (u : FreeCoordinates (rowIndex .null hm hk')) (c : Tangent → ℝ) (old : ℝ → ℝ) {P : ℝ}
    (se wp pp sp q : ℕ) (hP : 2≤P) (hH : 1≤T.H) (hw : 0<T.w) (hK : 0≤T.K)
    (hη : T.η≤(P^pp)⁻¹) (hNorm : P^pp≤T.Bstar)
    (hδ : T.δ≤P^(-((q+pp*((k-2)^2+2):ℕ):ℝ))*T.H^(-(determinantLoss k:ℝ)))
    (a : SeedOrder k → ℤ) (t : ℝ)
    (h : WideEndpointData 2 (zeroNormal _ u) c old P T.w T.H se wp pp sp)
    (hW : SampledWideWidths k (zeroNormal _ u) c (fixedWideSeedPolynomial 1 T.w T.H a t) T.w T.H T.K)
    (hQuad : let E := rounded 1 T.w T.H a (.inl ()) + t*T.w/T.H
      P^(-(q:ℝ))*T.H^(-(determinantLoss k:ℝ))≤
        |quadraticDet k hD false (wideGraphR c/2) (wideGraphB c+wideGraphR c*E)
          (wideGraphB c*E+(wideGraphR c/2)*E^2)|) :
    u∈(baseWideNativeAtlas hD T.w T.H a t).domain T hD := by
  let F := zeroNormal (rowIndex .null hm hk') u
  let A := baseWideNativeAtlas hD T.w T.H a t
  let E := rounded 1 T.w T.H a (.inl ()) + t*T.w/T.H
  have hκ := h.κ_ne (by linarith : 0<P)
  have hc : ContDiffAt ℝ 2 c 0 := h.cSmooth.of_le (by exact_mod_cast (show 2≤2*k by omega))
  obtain ⟨hΓ0,hΓ,hRoot,hCG⟩ := centeredBaseParentGraph F c h.cCenter hc.continuousAt h.root hκ
  obtain ⟨hRaw,hRawDet⟩ := fixed_wide_base_determinant hD 1 T.w T.H a t F c hc h.cCenter h.cFlat h.cZZ h.root hκ
  have hRawDet' : |originalNormalPhase F 2 0|^((k-2)^2+2)*|(fderiv ℝ A.raw F).det| =
      1*|quadraticDet k hD false (wideGraphR c/2) (wideGraphB c+wideGraphR c*E)
        (wideGraphB c*E+(wideGraphR c/2)*E^2)| := by simpa only [one_mul] using hRawDet
  have hJ := wide_raw_cutoff (p:=pp) (q:=q) (s:=0) (n:=(k-2)^2+2) (le_trans (by norm_num) hP)
    hH (abs_nonneg _) h.κupper hQuad (by simp) hRawDet'
  have hJ' : T.δ≤|(fderiv ℝ A.raw F).det| := hδ.trans (by simpa only [add_zero] using hJ)
  have hY : tagSlicedOutput hm hk' hD A.raw A.slots A.seed u∈A.box T hD :=
    tagSlicedOutput_mem_wideOutputBox hm hk' hD A.raw A.slots A.seed T.K A.rowWidth u
      (base_native_output_widths hD F c A.seed A.seed_center hw (by linarith) hK h.cSmooth hCG hW)
  exact ⟨⟨hRaw,hΓ.of_le (by exact_mod_cast (show 2*k+1≤2*k+3 by omega)),hRoot⟩,
    hΓ0,hη.trans h.κlower,hJ',h.Bnorm.trans hNorm,hY,h.mixed_ne (by decide) (by linarith)⟩

theorem lifted_wide_tag_mem {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r)
    (hord : k+2≤2*(k-r)) (hm : 2≤r+2) (hk' : r+2+1≤k) (hk : r+2+2≤k)
    (T : WideTagContext k (r+2) hm hk) (u : FreeCoordinates
      (rowIndex .null hm hk'))
    (c : Tangent → ℝ) (old : ℝ → ℝ) {P : ℝ}
    (se wp pp sp q s : ℕ) (hP : 2≤P) (hH : 1≤T.H) (hw : 0<T.w) (hK : 0≤T.K)
    (hη : T.η≤(P^pp)⁻¹) (hNorm : P^pp≤T.Bstar)
    (hNC : (P^s)⁻¹≤|normalizationConstant k r hr|)
    (hδ : T.δ≤P^(-((q+s+pp*((k-r-2)^2+2):ℕ):ℝ))*T.H^(-(determinantLoss (k-r):ℝ)))
    (a : SeedOrder k → ℤ) (t : ℝ)
    (h : WideEndpointData (r+2) (zeroNormal _ u) c old P T.w T.H se wp pp sp)
    (hW : SampledWideWidths (k-r) (zeroNormal _ u) c (fixedWideSeedPolynomial 1 T.w T.H a t) T.w T.H T.K)
    (hQuad : let E := rounded 1 T.w T.H a (.inl ()) + t*T.w/T.H
      P^(-(q:ℝ))*T.H^(-(determinantLoss (k-r):ℝ))≤
        |quadraticDet (k-r) hD false (wideGraphR c/2) (wideGraphB c+wideGraphR c*E)
          (wideGraphB c*E+(wideGraphR c/2)*E^2)|) :
    u∈(liftedWideNativeAtlas hr hrk hD T.w T.H a t).domain T hD := by
  let F := zeroNormal (rowIndex .null hm hk') u
  let A := liftedWideNativeAtlas hr hrk hD T.w T.H a t
  let D := k-r
  have he : r+2-1=r+1 := by omega
  have hκ := h.κ_ne (by linarith : 0<P)
  have hc : ContDiffAt ℝ 2 c 0 := h.cSmooth.of_le (by exact_mod_cast (show 2≤2*k by omega))
  have hRoot' : ∀ᶠ v in 𝓝 (0:Tangent), originalNormalPhase F (r+1) ![c v,v 0,v 1]=0 :=
    he ▸ h.root
  obtain ⟨hΓ0,hΓ,hRoot,hCG⟩ := centeredLiftedParentGraph hr hrk F c h.cCenter hc.continuousAt hRoot' hκ
  obtain ⟨hRaw,hRawDet⟩ := fixed_wide_lifted_determinant hr hrk hD hord 1 T.w T.H a t F c hc
    h.cCenter h.cFlat h.cZZ hRoot' hκ
  have hJ := wide_raw_cutoff (p:=pp) (q:=q) (s:=s) (n:=(D-2)^2+2) (le_trans (by norm_num) hP)
    hH (abs_nonneg _) h.κupper hQuad hNC hRawDet
  have hY : tagSlicedOutput hm hk' hD A.raw A.slots A.seed u∈A.box T hD :=
    tagSlicedOutput_mem_wideOutputBox hm hk' hD A.raw A.slots A.seed T.K A.rowWidth u
      (lifted_native_output_widths hr hrk hD F c A.seed A.seed_center hw (by linarith) hK h.cSmooth hCG hW)
  rw [← he] at hRoot
  exact ⟨⟨hRaw,hΓ.of_le (by exact_mod_cast (show 2*D+1≤2*D+3 by omega)),hRoot⟩,
    hΓ0,hη.trans h.κlower,hδ.trans hJ,h.Bnorm.trans hNorm,hY,h.mixed_ne (by omega) (by linarith)⟩

end PaperI.WideRibbon
