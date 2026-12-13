import PaperILean.VerticalRibbonNativeTags
import PaperILean.VerticalRibbonPreparedIntervals
import PaperILean.VerticalRibbonTagCutoff

noncomputable section
namespace PaperI.VerticalRibbon

open Filter Set Matrix NullSlice MvPolynomial OrderMSlice OrderMIncidence
open StrongAtlas StrongAtlasFixedInjectivity StrongAtlasActualConstantColumn ParentLift WideRibbon
open DerivativeAtlasClosure (normalizationConstant)
open DeterminantChartDichotomy
open scoped Topology

theorem base_vertical_tag_mem {k : ℕ} (hD : 6≤k) (hm : 2≤2) (hk : 4≤k)
    (hk' : 2+1≤k) (w : Bool) (hJ : 1≤(if w then 2*k else k))
    (T : VerticalTagContext k 2 hm hk) (u : FreeCoordinates (rowIndex .null hm hk'))
    (c : Tangent → ℝ) (old : ℝ → ℝ) {P M K0 : ℝ}
    (wp pp sp q : ℕ) (hP : 0<P) (hL : 0<T.L) (hW : 0<T.W) (hK0 : 0≤K0) (hK : 0≤T.K)
    (hOrig : K0≤T.K) (hLin : (2:ℝ)^(2*k)*(((2*k).factorial:ℝ)^2*K0)≤T.K)
    (hη : T.η≤(P^pp)⁻¹) (hNorm : P^pp≤T.Bstar)
    (a : SeedOrder (if w then 2*k else k) → ℤ)
    (hδ : T.δ≤(P^(q+pp*((k-2)^2+2)))⁻¹ * verticalDetGain w (tD k) (rounded 1 T.W T.L a (.inl ())))
    (h : VerticalEndpointData 2 (zeroNormal _ u) c old P T.W T.L M wp pp sp)
    (hG : ∀ i j, i+j≤2*k → |spatialTaylorCoeff i j c|≤K0)
    (hRead : VerticalRoundedReadouts (if w then 2*k else k) (zeroNormal _ u) c
      (fixedWideSeedPolynomial 1 T.W T.L a 0) T.W T.L T.K)
    (hQuad : let e := rounded 1 T.W T.L a (.inl ())
      (P^q)⁻¹ * verticalDetGain w (tD k) e ≤
        |quadraticDet k hD w (longA (wideGraphB c) (wideGraphR c) e)
          (longMixed (wideGraphB c) (wideGraphR c) e) (longC (wideGraphR c))|) :
    u∈(baseVerticalNativeAtlas hD w hJ T.W T.L a 0).domain T hD := by
  let F := zeroNormal (rowIndex .null hm hk') u
  let A := baseVerticalNativeAtlas hD w hJ T.W T.L a 0
  let e := rounded 1 T.W T.L a (.inl ())
  have hκ := h.pivot_ne hP
  have hc : ContDiffAt ℝ 2 c 0 := h.cSmooth.of_le (by exact_mod_cast (show 2≤2*k by omega))
  obtain ⟨hΓ0,hΓ,hRoot,hCG⟩ := centeredBaseParentGraph F c h.cCenter hc.continuousAt h.root hκ
  obtain ⟨hRaw,hRawDet⟩ := fixed_vertical_base_determinant hD w hJ 1 T.W T.L a 0 F c hc
    h.cCenter h.cFlat h.cZZ h.root hκ
  have hRawDet' : |originalNormalPhase F 2 0|^((k-2)^2+2)*|(fderiv ℝ A.raw F).det| =
      1*|quadraticDet k hD w (longA (wideGraphB c) (wideGraphR c) e)
        (longMixed (wideGraphB c) (wideGraphR c) e) (longC (wideGraphR c))| := by
    simpa only [one_mul,zero_mul,zero_div,add_zero] using hRawDet
  have hJdet := vertical_raw_cutoff (s:=0) hP (verticalDetGain_pos w (tD k) e).le
    (abs_nonneg _) h.κupper hQuad (by simp) hRawDet'
  have hJ' : T.δ≤|(fderiv ℝ A.raw F).det| :=
    hδ.trans (by simpa only [add_zero] using hJdet)
  obtain ⟨hψ0,hψ,_⟩ := vertical_tag_shear_data hJ 1 T.W T.L a 0 (2*k)
  obtain ⟨hScalar,hGraph⟩ := vertical_fixed_tag_intervals hD (le_rfl : k≤k) w hJ
    hW hL hK hK0 hOrig hLin F c h.cSmooth a hG hRead
  have hY : verticalTagSlicedOutput hm hk' hD A.raw A.slots A.matrix u∈A.box T hD :=
    verticalTagSlicedOutput_mem_outputBox hm hk' hD A.raw A.slots A.matrix T.K A.rowWidth u
      (base_vertical_native_intervals hD F c A.seed A.seed_center A.matrix _ _ _ _
        hψ.continuousAt hψ0 hCG hScalar hGraph)
  exact ⟨⟨hRaw,hΓ.of_le (by exact_mod_cast (show 2*k+1≤2*k+3 by omega)),hRoot⟩,
    hΓ0,hη.trans h.κlower,hJ',h.Bnorm.trans hNorm,hY,h.mixed_ne hm hP⟩

theorem lifted_vertical_tag_mem {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r)
    (hord : k+2≤2*(k-r)) (hm : 2≤r+2) (hk : r+2+2≤k)
    (hk' : r+2+1≤k) (w : Bool) (hJ : 1≤(if w then 2*(k-r) else k))
    (T : VerticalTagContext k (r+2) hm hk) (u : FreeCoordinates (rowIndex .null hm hk'))
    (c : Tangent → ℝ) (old : ℝ → ℝ) {P M K0 : ℝ}
    (wp pp sp q s : ℕ) (hP : 0<P) (hL : 0<T.L) (hW : 0<T.W) (hK0 : 0≤K0) (hK : 0≤T.K)
    (hOrig : K0≤T.K) (hLin : (2:ℝ)^(2*(k-r))*(((2*(k-r)).factorial:ℝ)^2*K0)≤T.K)
    (hη : T.η≤(P^pp)⁻¹) (hNorm : P^pp≤T.Bstar) (hNC : (P^s)⁻¹≤|normalizationConstant k r hr|)
    (a : SeedOrder (if w then 2*(k-r) else k) → ℤ)
    (hδ : T.δ≤(P^(q+s+pp*((k-r-2)^2+2)))⁻¹ *
      verticalDetGain w (tD (k-r)) (rounded 1 T.W T.L a (.inl ())))
    (h : VerticalEndpointData (r+2) (zeroNormal _ u) c old P T.W T.L M wp pp sp)
    (hG : ∀ i j, i+j≤2*(k-r) → |spatialTaylorCoeff i j c|≤K0)
    (hRead : VerticalRoundedReadouts (if w then 2*(k-r) else k) (zeroNormal _ u) c
      (fixedWideSeedPolynomial 1 T.W T.L a 0) T.W T.L T.K)
    (hQuad : let e := rounded 1 T.W T.L a (.inl ())
      (P^q)⁻¹ * verticalDetGain w (tD (k-r)) e ≤
        |quadraticDet (k-r) hD w (longA (wideGraphB c) (wideGraphR c) e)
          (longMixed (wideGraphB c) (wideGraphR c) e) (longC (wideGraphR c))|) :
    u∈(liftedVerticalNativeAtlas hr hrk hD w hJ T.W T.L a 0).domain T hD := by
  let F := zeroNormal (rowIndex .null hm hk') u
  let A := liftedVerticalNativeAtlas hr hrk hD w hJ T.W T.L a 0
  let D := k-r
  let e := rounded 1 T.W T.L a (.inl ())
  have hOrder : r+2-1=r+1 := by omega
  have hκ := h.pivot_ne hP
  have hc : ContDiffAt ℝ 2 c 0 := h.cSmooth.of_le (by exact_mod_cast (show 2≤2*k by omega))
  have hRoot' : ∀ᶠ v in 𝓝 (0:Tangent), originalNormalPhase F (r+1) ![c v,v 0,v 1]=0 :=
    hOrder ▸ h.root
  obtain ⟨hΓ0,hΓ,hRoot,hCG⟩ := centeredLiftedParentGraph hr hrk F c h.cCenter hc.continuousAt hRoot' hκ
  obtain ⟨hRaw,hRawDet⟩ := fixed_vertical_lifted_determinant hr hrk hD hord w hJ 1 T.W T.L a 0 F c hc
    h.cCenter h.cFlat h.cZZ hRoot' hκ
  have hRawDet' : |originalNormalPhase F (r+2) 0|^((D-2)^2+2)*|(fderiv ℝ A.raw F).det| =
      |normalizationConstant k r hr| *
        |quadraticDet D hD w (longA (wideGraphB c) (wideGraphR c) e)
          (longMixed (wideGraphB c) (wideGraphR c) e) (longC (wideGraphR c))| := by
    simpa only [zero_mul,zero_div,add_zero] using hRawDet
  have hJdet := vertical_raw_cutoff hP (verticalDetGain_pos w (tD D) e).le
    (abs_nonneg _) h.κupper hQuad hNC hRawDet'
  obtain ⟨hψ0,hψ,_⟩ := vertical_tag_shear_data hJ 1 T.W T.L a 0 (2*k)
  obtain ⟨hScalar,hGraph⟩ := vertical_fixed_tag_intervals hD (Nat.sub_le k r) w hJ
    hW hL hK hK0 hOrig hLin F c h.cSmooth a hG hRead
  have hY : verticalTagSlicedOutput hm hk' hD A.raw A.slots A.matrix u∈A.box T hD :=
    verticalTagSlicedOutput_mem_outputBox hm hk' hD A.raw A.slots A.matrix T.K A.rowWidth u
      (lifted_vertical_native_intervals hr hrk hD (by omega) F c A.seed A.seed_center A.matrix _ _ _ _
        hψ hψ0 h.cSmooth hCG hScalar hGraph)
  rw [← hOrder] at hRoot
  exact ⟨⟨hRaw,hΓ.of_le (by exact_mod_cast (show 2*D+1≤2*D+3 by omega)),hRoot⟩,
    hΓ0,hη.trans h.κlower,hδ.trans hJdet,h.Bnorm.trans hNorm,hY,h.mixed_ne hm hP⟩

end PaperI.VerticalRibbon
