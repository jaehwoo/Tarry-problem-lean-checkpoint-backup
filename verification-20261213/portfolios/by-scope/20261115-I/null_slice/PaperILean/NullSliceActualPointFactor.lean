import PaperILean.NullSliceActualGraph

/-! Pass the full restored parent output map to the verified original
coefficient--point disintegration. -/

noncomputable section
namespace PaperI.NullSlice

open Filter MeasureTheory Set OrderMIncidence OrderMSlice
open NormalFibers (FrameSpace)
open StrongAtlasActualConstantColumn (Tangent)
open scoped Topology

theorem restoredGraphHadFDerivAt {k m : ℕ} {hm : 2 ≤ m} {hk : m + 1 ≤ k}
    (T : CoefficientSpace k → FreeCoordinates (rowIndex .null hm hk) × FrameSpace)
    (Γ : CoefficientSpace k × Tangent → ℝ) (u : FreeCoordinates (rowIndex .null hm hk))
    (hT : DifferentiableAt ℝ T (zeroNormal (rowIndex .null hm hk) u))
    (hRows : (fun P => (T P).2) =ᶠ[𝓝 (zeroNormal (rowIndex .null hm hk) u)] fourGraphRows Γ) :
    let r := rowIndex .null hm hk
    fderiv ℝ (fourGraphRows Γ ∘ (splitCoefficients r).symm) (u,0) =
      (ContinuousLinearMap.snd ℝ (FreeCoordinates r) FrameSpace).comp
        (fderiv ℝ (T ∘ (splitCoefficients r).symm) (u,0)) := by
  let r := rowIndex .null hm hk
  let E := splitCoefficients r
  dsimp only
  change fderiv ℝ (fourGraphRows Γ ∘ E.symm) (u,0) = _
  have h := E.symm.continuous.continuousAt hRows
  change (fun P => (T (E.symm P)).2) =ᶠ[𝓝 (u,0)] (fourGraphRows Γ ∘ E.symm) at h
  rw [← h.fderiv_eq]
  let S := ContinuousLinearMap.snd ℝ (FreeCoordinates r) FrameSpace
  have d := hT.hasFDerivAt.comp (u,0) E.symm.toContinuousLinearMap.hasFDerivAt
  have hd : fderiv ℝ (T ∘ E.symm) (u,0) = _ := d.fderiv
  change fderiv ℝ (fun P => (T (E.symm P)).2) (u,0) =
    S.comp (fderiv ℝ (T ∘ E.symm) (u,0))
  exact (S.hasFDerivAt.comp (u,0) d).fderiv.trans (congrArg (fun D => S.comp D) hd.symm)

/-- The two stated pivot bounds are independent of the final slice
determinant. All field and measure hypotheses are the original I2345
ones, and its four-row Haar factor is used by that theorem. -/
def pointFactorOfRestoredGraph {k m : ℕ} {hm : 2 ≤ m} {hk : m + 1 ≤ k}
    (X : CoefficientPointSheet k m .null hm hk)
    (U : Set (FreeCoordinates (rowIndex .null hm hk)))
    (V : Set (CoefficientSpace k))
    (T : CoefficientSpace k → FreeCoordinates (rowIndex .null hm hk) × FrameSpace)
    (Γ : CoefficientSpace k × Tangent → ℝ)
    (B : Set (FreeCoordinates (rowIndex .null hm hk)))
    (δ η : ℝ) (N : ℕ) (hδ : 0 < δ) (hη : 0 < η)
    (hUmeas : MeasurableSet U) (hBmeas : MeasurableSet B)
    (hU : ∀ p ∈ X.S, p.1.1 ∈ U)
    (hImage : nullSlicedOutput hm hk T '' U ⊆ B)
    (hV : ∀ u ∈ U, zeroNormal (rowIndex .null hm hk) u ∈ V)
    (hSmooth : ∀ u ∈ U, ContDiffAt ℝ 1 T (zeroNormal (rowIndex .null hm hk) u))
    (hRows : ∀ u ∈ U, (fun F => (T F).2) =ᶠ[𝓝 (zeroNormal (rowIndex .null hm hk) u)] fourGraphRows Γ)
    (hΓ : ∀ u ∈ U, ContDiffAt ℝ 3 Γ (zeroNormal (rowIndex .null hm hk) u,0))
    (hΓ0 : ∀ u ∈ U, Γ (zeroNormal (rowIndex .null hm hk) u,0) = 0)
    (hRoot : ∀ u ∈ U, ∀ᶠ p in 𝓝 (zeroNormal (rowIndex .null hm hk) u,0),
      originalNormalPhase p.1 (m-1) ![Γ p,p.2 0,p.2 1] = 0)
    (hκ : ∀ u ∈ U, η ≤ |originalNormalPhase (zeroNormal (rowIndex .null hm hk) u) m 0|)
    (hDet : ∀ u ∈ U,
      δ ≤ |(fderiv ℝ (T ∘ (splitCoefficients (rowIndex .null hm hk)).symm) (u, 0)).det|)
    (hFiber : ∀ y, (V ∩ T ⁻¹' {y}).encard ≤ N) :
    PointFactorInputs k m .null hm hk := by
  let r := rowIndex .null hm hk
  let e := (m-1).factorial
  have he : 0 < (e : ℝ) := by positivity
  let C := ((e : ℝ) / η)^4
  have hC : 0 < C := pow_pos (div_pos he hη) 4
  have hκne (u : FreeCoordinates r) (hu : u ∈ U) :
      originalNormalPhase (zeroNormal r u) m 0 ≠ 0 :=
    abs_pos.mp (hη.trans_le (hκ u hu))
  have hTrans (u : FreeCoordinates r) (hu : u ∈ U) :=
    actual_null_graph_transverse hm hk Γ u (hΓ u hu) (hΓ0 u hu) (hRoot u hu) (hκne u hu)
  refine pointFactorOfFullMap X U V T B δ C N hδ hC hUmeas hBmeas hU hImage hV hSmooth ?_ hDet ?_ hFiber
  · intro u hu
    have h : (fun v => (T (zeroNormal r v)).2) =ᶠ[𝓝 u]
        (fun v => fourGraphRows Γ (zeroNormal r v)) :=
      (zeroNormal r).continuous.continuousAt (hRows u hu)
    exact h.trans (hTrans u hu).1
  · intro u hu
    let L := (fderiv ℝ (fourGraphRows Γ ∘ (splitCoefficients r).symm) (u,0)).comp
      (ContinuousLinearMap.inr ℝ (FreeCoordinates r) NormalRows)
    refine ⟨L, ?_,?_⟩
    · have h : L.det = ((e : ℝ) / originalNormalPhase (zeroNormal r u) m 0)^4 :=
        (hTrans u hu).2
      rw [h,abs_pow,abs_div,abs_of_pos he]
      exact pow_le_pow_left₀ (div_nonneg he.le (abs_nonneg _))
        (div_le_div_of_nonneg_left he.le hη (hκ u hu)) 4
    · intro v
      have hf := restoredGraphHadFDerivAt T Γ u ((hSmooth u hu).differentiableAt le_rfl) (hRows u hu)
      exact (congrArg (fun A => A (0,v)) hf).symm

end PaperI.NullSlice
