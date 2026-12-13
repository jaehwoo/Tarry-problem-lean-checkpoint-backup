import PaperILean.Nov18CollarGraphTransport
import PaperILean.OriginalWideRibbonFixedTags

/-! A fixed normalized null slice for a general invertible collar chart.
All deleted rows are the actual four physical graph outputs. -/

noncomputable section
namespace PaperI.CollarVolume
open Filter Set MeasureTheory OrderMIncidence OrderMSlice WideRibbon NullSlice
open StrongAtlas StrongAtlasActualConstantColumn
open NormalFibers (FrameSpace)
open scoped Topology ENNReal

theorem split_det_factor {k : ℕ} (r : Fin 4 ↪ MonomialIndex k)
    (Q : CoefficientSpace k →L[ℝ] CoefficientSpace k) (raw : CoefficientSpace k → CoefficientSpace k)
    (u : FreeCoordinates r) (h : DifferentiableAt ℝ raw (zeroNormal r u)) :
    |(fderiv ℝ (splitCoefficients r ∘ Q ∘ raw ∘ (splitCoefficients r).symm) (u,0)).det| =
      |Q.det| * |(fderiv ℝ raw (zeroNormal r u)).det| := by
  let E := splitCoefficients r
  let D := fderiv ℝ raw (zeroNormal r u)
  have ha := h.hasFDerivAt.comp (u,0) E.symm.toContinuousLinearMap.hasFDerivAt
  have hb := E.toContinuousLinearMap.hasFDerivAt.comp (u,0) (Q.hasFDerivAt.comp (u,0) ha)
  have hC : fderiv ℝ (splitCoefficients r ∘ Q ∘ raw ∘ E.symm) (u,0) =
      E.toContinuousLinearMap.comp ((Q.comp D).comp E.symm.toContinuousLinearMap) := by
    rw [← ContinuousLinearMap.comp_assoc]
    exact hb.fderiv
  rw [hC]
  change |LinearMap.det (E.toLinearEquiv.toLinearMap ∘ₗ (Q.toLinearMap.comp D.toLinearMap) ∘ₗ E.symm.toLinearEquiv.toLinearMap)| = _
  refine (congrArg abs (LinearMap.det_conj (Q.toLinearMap.comp D.toLinearMap) E.toLinearEquiv)).trans ?_
  rw [LinearMap.det_comp,abs_mul]

def restoredOutput {k D : ℕ} (r : Fin 4 ↪ MonomialIndex k) (hD : 6≤D)
    (j : GraphRows false D ↪ MonomialIndex k) (ψ : Tangent → Tangent) :=
  (reorderOutput r ((widePhysicalGraphRows D hD).trans j)).toContinuousLinearMap.comp
    (CollarGraph.restoreQuadratic hD false j ψ)

theorem restoredOutput_abs_det {k D : ℕ} (r : Fin 4 ↪ MonomialIndex k) (hD : 6≤D)
    (j : GraphRows false D ↪ MonomialIndex k) {ψ : Tangent → Tangent}
    (hs : ContDiffAt ℝ 2 ψ 0) (h0 : ψ 0=0) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : HasFDerivAt ψ (BinaryExternalJetTransport.matrixLinear M) 0) (hn : M.det≠0) :
    |(restoredOutput r hD j ψ).det| = (M.det^4)⁻¹ := by
  have he := (CollarGraph.restoreQuadratic_det hD false j hs h0 M hM).2 hn
  have hq : (CollarGraph.restoreQuadratic hD false j ψ).det = (M.det^4)⁻¹ := by
    simpa only [one_div] using (eq_div_iff (pow_ne_zero 4 hn)).2 he
  change |LinearMap.det ((reorderOutput r ((widePhysicalGraphRows D hD).trans j)).toLinearEquiv.toLinearMap.comp (CollarGraph.restoreQuadratic hD false j ψ).toLinearMap)| = _
  rw [LinearMap.det_comp,abs_mul]
  change |(reorderOutput r ((widePhysicalGraphRows D hD).trans j)).toContinuousLinearMap.det| * |(CollarGraph.restoreQuadratic hD false j ψ).det| = _
  rw [reorderOutput_abs_det,one_mul,hq,abs_of_nonneg]
  positivity

def collarFreeOutput {k m D : ℕ} (hm : 2≤m) (hk : m+1≤k) (hD : 6≤D)
    (raw : CoefficientSpace k → CoefficientSpace k) (j : GraphRows false D ↪ MonomialIndex k)
    (ψ : Tangent → Tangent) :=
  let r := rowIndex .null hm hk
  nullSlicedOutput hm hk (splitCoefficients r ∘ restoredOutput r hD j ψ ∘ raw)

def collarDomain {k m D : ℕ} (hm : 2≤m) (hk : m+1≤k) (hD : 6≤D)
    (raw : CoefficientSpace k → CoefficientSpace k) (j : GraphRows false D ↪ MonomialIndex k)
    (ψ : Tangent → Tangent) (Γ : CoefficientSpace k × Tangent → ℝ)
    (B : Set (FreeCoordinates (rowIndex .null hm hk))) (η δ Bstar : ℝ) :=
  tagPositiveDetDomain (rowIndex .null hm hk) m (2*D+1) raw Γ B
    (collarFreeOutput hm hk hD raw j ψ) η δ Bstar

theorem collarDomain_measurable {k m D : ℕ} (hm : 2≤m) (hk : m+2≤k) (hD : 6≤D)
    (raw : CoefficientSpace k → CoefficientSpace k) (j : GraphRows false D ↪ MonomialIndex k)
    (ψ : Tangent → Tangent) (Γ : CoefficientSpace k × Tangent → ℝ)
    (B : Set (FreeCoordinates (rowIndex .null hm (by omega : m+1≤k)))) (η δ Bstar : ℝ)
    (hB : MeasurableSet B) :
    MeasurableSet (collarDomain hm (by omega) hD raw j ψ Γ B η δ Bstar) := by
  apply tagPositiveDetDomain_measurable _ _ _ _ _ _ _ _ _ _ hB
    (wide_normal_value_at_zero_continuous (by omega) hk) (wide_raw_mixed_continuous hm (by omega))
  intro u hu
  let r := rowIndex .null hm (by omega : m+1≤k)
  have hy : ContinuousAt (raw ∘ zeroNormal r) u := hu.1.continuousAt.comp (zeroNormal r).continuous.continuousAt
  exact ((splitCoefficients r).continuous.continuousAt.comp
    ((restoredOutput r hD j ψ).continuous.continuousAt.comp hy)).fst.continuousWithinAt

theorem collar_output_in_box {k m D : ℕ} (hm : 2≤m) (hk : m+1≤k) (hD : 6≤D)
    (raw : CoefficientSpace k → CoefficientSpace k) (j : GraphRows false D ↪ MonomialIndex k)
    (ψ : Tangent → Tangent) (b : MonomialIndex k → ℝ) (A : ℝ) (u : FreeCoordinates (rowIndex .null hm hk))
    (H : ∀ q, |CollarGraph.restoreQuadratic hD false j ψ (raw (zeroNormal _ u)) q| ≤ A*b q) :
    let r := rowIndex .null hm hk
    let s := (widePhysicalGraphRows D hD).trans j
    collarFreeOutput hm hk hD raw j ψ u ∈ symmetricOutputBox (fun i : FreeIndex r => A*b (freePlacement r s i).val) := by
  apply mem_symmetricOutputBox.mpr
  intro i
  exact H _

open private PaperI.WideRibbon.regularGraph_of_tag from PaperILean.OriginalWideRibbonTagPointInputs in
theorem collarDomain_regular {k m D : ℕ} (hm : 2≤m) (hk : m+1≤k) (hD : 6≤D)
    (raw : CoefficientSpace k → CoefficientSpace k) (j : GraphRows false D ↪ MonomialIndex k)
    (ψ : Tangent → Tangent) (Γ : CoefficientSpace k × Tangent → ℝ)
    (B : Set (FreeCoordinates (rowIndex .null hm hk))) {η δ Bstar : ℝ} (hη : 0<η)
    (u : FreeCoordinates (rowIndex .null hm hk)) (hu : u ∈ collarDomain hm hk hD raw j ψ Γ B η δ Bstar) :
    RegularGraph .null m (zeroNormal _ u) ∧ coefficientEuclideanNorm (zeroNormal _ u) ≤ Bstar :=
  ⟨PaperI.WideRibbon.regularGraph_of_tag hm hk hD raw Γ B _ hη u hu,hu.2.2.2.2.1⟩

theorem collarDomain_fiber_regular {k m D : ℕ} (hm : 2≤m) (hk : m+1≤k) (hD : 6≤D)
    (raw : CoefficientSpace k → CoefficientSpace k) (j : GraphRows false D ↪ MonomialIndex k)
    (ψ : Tangent → Tangent) (Γ : CoefficientSpace k × Tangent → ℝ)
    (B : Set (FreeCoordinates (rowIndex .null hm hk))) {η δ Bstar : ℝ} (hη : 0<η) (hδ : 0<δ)
    (u : FreeCoordinates (rowIndex .null hm hk)) (hu : u ∈ collarDomain hm hk hD raw j ψ Γ B η δ Bstar) :
    WideRegularPoint m (zeroNormal _ u) ∧ (fderiv ℝ raw (zeroNormal _ u)).det≠0 := by
  let r := rowIndex .null hm hk
  let F := zeroNormal r u
  let c := fun v : Tangent => Γ (F,v)
  have hκ : originalNormalPhase F m 0 ≠ 0 := abs_pos.mp (hη.trans_le hu.2.2.1)
  have hΓ : ContDiffAt ℝ 3 Γ (F,0) :=
    hu.1.2.1.of_le (by exact_mod_cast (show 3≤2*D+1 by omega))
  obtain ⟨hc,hc1,hzz⟩ := widePhysical_flat_graph hm hk Γ u hΓ hu.2.1 hu.1.2.2 hκ
  have hC : Tendsto (fun v : Tangent => (F,v)) (𝓝 0) (𝓝 (F,0)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hEq : ∀ᶠ v in 𝓝 (0:Tangent), originalNormalPhase F (m-1) ![c v,v 0,v 1]=0 :=
    hC.eventually hu.1.2.2
  exact ⟨⟨c,hc.of_le (by norm_num),hu.2.1,hc1,hzz,hEq,hκ⟩,abs_pos.mp (hδ.trans_le hu.2.2.2.1)⟩

theorem collarDomain_volume {k m D : ℕ} (hm : 2≤m) (hk : m+2≤k) (hD : 6≤D)
    (raw : CoefficientSpace k → CoefficientSpace k) (j : GraphRows false D ↪ MonomialIndex k)
    (ψ : Tangent → Tangent) (hs : ContDiffAt ℝ 2 ψ 0) (h0 : ψ 0=0)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : HasFDerivAt ψ (BinaryExternalJetTransport.matrixLinear M) 0)
    (hn : M.det≠0) (Γ : CoefficientSpace k × Tangent → ℝ)
    (hRows : ∀ F, ContDiffAt ℝ (2*D:ℕ) (fun v => Γ (F,v)) 0 →
      ∀ i, raw F (j i) = graphTaylorReadout ((fun v => Γ (F,v)) ∘ ψ) i)
    (B : Set (FreeCoordinates (rowIndex .null hm (by omega : m+1≤k)))) (η δ Bstar : ℝ)
    (hη : 0<η) (hδ : 0<δ) (hB : MeasurableSet B) (N : ℕ)
    (hFib : ∀ y, ((zeroNormal (rowIndex .null hm (by omega : m+1≤k)) ''
      collarDomain hm (by omega) hD raw j ψ Γ B η δ Bstar) ∩ raw ⁻¹' {y}).encard≤N) :
    volume (collarDomain hm (by omega) hD raw j ψ Γ B η δ Bstar) ≤
      ENNReal.ofReal (((M.det^4)⁻¹ * δ / (((m-1).factorial:ℝ)/η)^4)⁻¹) * N * volume B := by
  let r := rowIndex .null hm (by omega : m+1≤k)
  let Q := restoredOutput r hD j ψ
  let T := splitCoefficients r ∘ Q ∘ raw
  let U := collarDomain hm (by omega) hD raw j ψ Γ B η δ Bstar
  let Φ := T ∘ (splitCoefficients r).symm
  let C := (((m-1).factorial:ℝ)/η)^4
  have he : 0<((m-1).factorial:ℝ) := by positivity
  have hC : 0<C := pow_pos (div_pos he hη) _
  have hQ := restoredOutput_abs_det r hD j hs h0 M hM hn
  have hκ (u : FreeCoordinates r) (hu : u∈U) :
      originalNormalPhase (zeroNormal r u) m 0 ≠ 0 := abs_pos.mp (hη.trans_le hu.2.2.1)
  have hTrans (u : FreeCoordinates r) (hu : u∈U) := actual_null_graph_transverse hm (by omega) Γ u
    (hu.1.2.1.of_le (by exact_mod_cast (show 3≤2*D+1 by omega))) hu.2.1 hu.1.2.2 (hκ u hu)
  have hSm (u : FreeCoordinates r) (hu : u∈U) : ContDiffAt ℝ 1 T (zeroNormal r u) :=
    (splitCoefficients r).contDiff.contDiffAt.comp _ (Q.contDiff.contDiffAt.comp _ hu.1.1)
  have hΦ (u : FreeCoordinates r) (hu : u∈U) : ContDiffAt ℝ 1 Φ (u,0) :=
    (hSm u hu).comp (u,0) (splitCoefficients r).symm.contDiff.contDiffAt
  have hR (u : FreeCoordinates r) (hu : u∈U) :
      (fun F => (T F).2) =ᶠ[𝓝 (zeroNormal r u)] fourGraphRows Γ := by
    have hNear : ∀ᶠ F in 𝓝 (zeroNormal r u), ContDiffAt ℝ (2*D+1:ℕ) Γ (F,0) :=
      (continuousAt_id.prodMk continuousAt_const) (hu.1.2.1.eventually (ENat.natCast_ne_coe_top _))
    filter_upwards [hNear] with F hf
    have hG : ContDiffAt ℝ (2*D:ℕ) (fun v => Γ (F,v)) 0 :=
      (hf.of_le (by exact_mod_cast (Nat.le_succ (2*D)))).comp 0 (contDiffAt_const.prodMk contDiffAt_id)
    apply funext
    intro i
    exact (reorderOutput_readNormal r ((widePhysicalGraphRows D hD).trans j)
      (CollarGraph.restoreQuadratic hD false j ψ (raw F)) i).trans
      (CollarGraph.restoreQuadratic_four hD j hs h0 M hM hn Γ F (raw F)
        (hG.of_le (by exact_mod_cast (show 2≤2*D by omega))) (hRows F hG) i)
  have hzero (u : FreeCoordinates r) (hu : u∈U) :
      (fun v => (Φ (v,0)).2) =ᶠ[𝓝 u] (fun _ => 0) := by
    have hh : (fun v => (T (zeroNormal r v)).2) =ᶠ[𝓝 u] (fun v => fourGraphRows Γ (zeroNormal r v)) :=
      (zeroNormal r).continuous.continuousAt (hR u hu)
    exact hh.trans (hTrans u hu).1
  have hdetPos : 0<(M.det^4)⁻¹ := inv_pos.mpr (by positivity)
  refine measure_preimage_le_of_det_and_multiplicity volume
    (collarDomain_measurable hm hk hD raw j ψ Γ B η δ Bstar hB) hB
    (T:=slicedMap Φ) (fun _ ⟨u,hu,e⟩ => e ▸ hu.2.2.2.2.2.1)
    (fun u hu => slicedMap_contDiffAt Φ u (hΦ u hu)) (div_pos (mul_pos hdetPos hδ) hC) ?_ N ?_
  · intro u hu
    let A := (fderiv ℝ (fourGraphRows Γ ∘ (splitCoefficients r).symm) (u,0)).comp
      (ContinuousLinearMap.inr ℝ (FreeCoordinates r) FrameSpace)
    have hA : |A.det| ≤ C := by
      rw [show A.det = (((m-1).factorial:ℝ) / originalNormalPhase (zeroNormal r u) m 0)^4 from (hTrans u hu).2,
        abs_pow,abs_div,abs_of_pos he]
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left he.le hη hu.2.2.1) _
    have hcols (v : FrameSpace) : (fderiv ℝ Φ (u,0) (0,v)).2 = A v :=
      (congrArg (fun D => D (0,v)) (restoredGraphHadFDerivAt T Γ u ((hSm u hu).differentiableAt le_rfl) (hR u hu))).symm
    have hdet := slicedMap_det Φ u ((hΦ u hu).differentiableAt le_rfl) (hzero u hu) A hcols
    have hraw := split_det_factor r Q raw u (hu.1.1.differentiableAt le_rfl)
    change |(fderiv ℝ Φ (u,0)).det| = |(restoredOutput r hD j ψ).det| * _ at hraw
    rw [hQ,hdet,abs_mul] at hraw
    apply (div_le_iff₀ hC).2
    exact (mul_le_mul_of_nonneg_left hu.2.2.2.1 hdetPos.le).trans
      (hraw.symm.le.trans (mul_le_mul_of_nonneg_left hA (abs_nonneg _)))
  · intro y
    let V := zeroNormal r '' U
    let W := (splitCoefficients r).symm ⁻¹' V
    have hU (u : FreeCoordinates r) (hu : u∈U) : (u,(0:FrameSpace))∈W := ⟨u,hu,rfl⟩
    apply (slicedMap_preimages_le Φ U W hU (fun u hu => (hzero u hu).eq_of_nhds) y).trans
    have hQE : Q.det≠0 := abs_pos.mp (hQ.symm ▸ hdetPos)
    let Qe := Q.toContinuousLinearEquivOfDetNeZero hQE
    have hfib := fixedOutput_fiber_le raw (splitCoefficients r ∘ Q)
      ((splitCoefficients r).injective.comp Qe.injective) V N hFib
    refine (Function.Embedding.encard_le (t:=V ∩ T ⁻¹' {(y,(0:FrameSpace))}) ?_).trans (hfib _)
    refine ⟨fun p => ⟨(splitCoefficients r).symm p.val,p.prop⟩,?_⟩
    intro a b hh
    exact Subtype.ext ((splitCoefficients r).symm.injective (congrArg Subtype.val hh))

end PaperI.CollarVolume
