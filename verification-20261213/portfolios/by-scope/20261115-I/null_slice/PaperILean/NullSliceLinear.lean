import PaperILean.CompleteCoefficientPointDisintegration

/-! The coefficient slice and its actual four deleted outputs.  The square
map on the free coefficient axes is the restriction of the full map, with
the four physical graph outputs subsequently projected away. -/

noncomputable section

namespace PaperI.NullSlice

open Filter MeasureTheory Set OrderMIncidence
open scoped Topology

section Product

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Keep exactly the free input and output coordinates. -/
def slicedMap (T : A × B → A × B) (a : A) : A := (T (a, 0)).1

private theorem insertedDerivative (a : A) :
    HasFDerivAt (fun v : A => (v, (0 : B))) (ContinuousLinearMap.inl ℝ A B) a :=
  (ContinuousLinearMap.inl ℝ A B).hasFDerivAt

theorem slicedMap_contDiffAt (T : A × B → A × B) (a : A)
    (h : ContDiffAt ℝ 1 T (a, 0)) : ContDiffAt ℝ 1 (slicedMap T) a := by
  change ContDiffAt ℝ 1 (Prod.fst ∘ T ∘ fun u => (u, (0 : B))) a
  exact contDiffAt_fst.comp a (h.comp a (contDiffAt_id.prodMk contDiffAt_const))

/-- A local identity of the physical normalization outputs along the slice
makes the lower-left differential block zero. The other three blocks may
vary with the phase. No determinant or local injectivity is assumed. -/
theorem slicedMap_det (T : A × B → A × B) (a : A)
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    (h : DifferentiableAt ℝ T (a, 0))
    (hzero : (fun u => (T (u, 0)).2) =ᶠ[𝓝 a] (fun _ : A => (0 : B)))
    (L : B →L[ℝ] B)
    (hL : ∀ v, (fderiv ℝ T (a, 0) (0, v)).2 = L v) :
    (fderiv ℝ T (a, 0)).det = (fderiv ℝ (slicedMap T) a).det * L.det := by
  let D := fderiv ℝ T (a, 0)
  let D₁ := fderiv ℝ (slicedMap T) a
  let ins := ContinuousLinearMap.inl ℝ A B
  let p₁ := ContinuousLinearMap.fst ℝ A B
  let p₂ := ContinuousLinearMap.snd ℝ A B
  have hd : HasFDerivAt T D (a, 0) := h.hasFDerivAt
  have hi : HasFDerivAt (fun v : A => (v, (0 : B))) ins a := insertedDerivative a
  have hfirst : D₁ = p₁.comp (D.comp ins) :=
    (p₁.hasFDerivAt.comp a (hd.comp a hi)).fderiv
  have hsecond : p₂.comp (D.comp ins) = 0 := by
    have hf := (p₂.hasFDerivAt.comp a (hd.comp a hi)).fderiv
    change fderiv ℝ (fun u => (T (u, 0)).2) a = _ at hf
    rw [hzero.fderiv_eq, fderiv_const] at hf
    exact hf.symm
  have hdiag (u : A) : D (u, 0) = (D₁ u, 0) := by
    apply Prod.ext
    · rw [hfirst]
      rfl
    · exact congrArg (fun p : A →L[ℝ] B => p u) hsecond
  exact det_product_triangle D.toLinearMap D₁.toLinearMap L.toLinearMap hdiag hL

omit [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℝ B] in
/-- Slice fibers have at most the cardinality of the corresponding full
fiber with all deleted outputs restored at zero. -/
theorem slicedMap_preimages_le (T : A × B → A × B) (U : Set A) (V : Set (A × B))
    (hU : ∀ u ∈ U, (u, (0 : B)) ∈ V)
    (hzero : ∀ u ∈ U, (T (u, 0)).2 = 0) (y : A) :
    (U ∩ slicedMap T ⁻¹' {y}).encard ≤ (V ∩ T ⁻¹' {(y, (0 : B))}).encard := by
  apply Function.Embedding.encard_le
  refine ⟨fun a => ⟨(a.val, 0), hU a.val a.prop.1, ?_⟩, ?_⟩
  · exact Prod.ext a.prop.2 (hzero a.val a.prop.1)
  · intro a b h
    apply Subtype.ext
    exact congrArg (fun p : ↥(V ∩ T ⁻¹' {(y, (0 : B))}) => p.val.1) h

end Product

section PointFactor

open OrderMSlice
open NormalFibers (FrameSpace)

/-- Insert the actual null monomial axes with zero values. The retained
output reindexing is supplied by the caller's literal restored row list. -/
def nullSlicedOutput {k m : ℕ} (hm : 2 ≤ m) (hk : m + 1 ≤ k)
    (T : CoefficientSpace k → FreeCoordinates (rowIndex .null hm hk) × FrameSpace) :=
  slicedMap (T ∘ (splitCoefficients (rowIndex .null hm hk)).symm)

@[simp] theorem nullSlicedOutput_apply {k m : ℕ} (hm : 2 ≤ m) (hk : m + 1 ≤ k)
    (T : CoefficientSpace k → FreeCoordinates (rowIndex .null hm hk) × FrameSpace)
    (u : FreeCoordinates (rowIndex .null hm hk)) :
    nullSlicedOutput hm hk T u = (T (zeroNormal (rowIndex .null hm hk) u)).1 := rfl

/-- Build the accepted I2345 point-factor data from the physical graph rows
and the actual full-coefficient map. The normalization diagonal estimate
is independent of the Haar density already present in I2345. -/
def pointFactorOfFullMap {k m : ℕ} {hm : 2 ≤ m} {hk : m + 1 ≤ k}
    (X : CoefficientPointSheet k m .null hm hk)
    (U : Set (FreeCoordinates (rowIndex .null hm hk)))
    (V : Set (CoefficientSpace k))
    (T : CoefficientSpace k → FreeCoordinates (rowIndex .null hm hk) × FrameSpace)
    (B : Set (FreeCoordinates (rowIndex .null hm hk)))
    (δ C : ℝ) (N : ℕ) (hδ : 0 < δ) (hC : 0 < C)
    (hUmeas : MeasurableSet U) (hBmeas : MeasurableSet B)
    (hU : ∀ p ∈ X.S, p.1.1 ∈ U)
    (hImage : nullSlicedOutput hm hk T '' U ⊆ B)
    (hV : ∀ u ∈ U, zeroNormal (rowIndex .null hm hk) u ∈ V)
    (hSmooth : ∀ u ∈ U, ContDiffAt ℝ 1 T (zeroNormal (rowIndex .null hm hk) u))
    (hzero : ∀ u ∈ U,
      (fun v => (T (zeroNormal (rowIndex .null hm hk) v)).2) =ᶠ[𝓝 u] (fun _ => 0))
    (hDet : ∀ u ∈ U,
      δ ≤ |(fderiv ℝ (T ∘ (splitCoefficients (rowIndex .null hm hk)).symm) (u, 0)).det|)
    (hTransverse : ∀ u ∈ U,
      ∃ L : FrameSpace →L[ℝ] FrameSpace, |L.det| ≤ C ∧
        ∀ v, (fderiv ℝ (T ∘ (splitCoefficients (rowIndex .null hm hk)).symm) (u, 0) (0, v)).2 = L v)
    (hFiber : ∀ y, (V ∩ T ⁻¹' {y}).encard ≤ N) :
    PointFactorInputs k m .null hm hk := by
  let r := rowIndex .null hm hk
  let e := splitCoefficients r
  let f := T ∘ e.symm
  have hs (u : FreeCoordinates r) (hu : u ∈ U) : ContDiffAt ℝ 1 f (u, 0) :=
    (hSmooth u hu).comp (u, 0) e.symm.contDiff.contDiffAt
  refine { toCoefficientPointSheet := X
           freeSet := U
           output := nullSlicedOutput hm hk T
           outputBox := B
           lowerJacobian := δ / C
           multiplicity := N
           measurableFreeSet := hUmeas
           measurableOutputBox := hBmeas
           fullSliceBound := hU
           outputBoxContains := hImage
           outputSmooth := fun u hu => slicedMap_contDiffAt f u (hs u hu)
           lowerJacobian_pos := div_pos hδ hC
           determinantBound := ?_
           multiplicityBound := ?_ }
  · intro u hu
    obtain ⟨L, hL, hcol⟩ := hTransverse u hu
    have h := slicedMap_det f u ((hs u hu).differentiableAt le_rfl) (hzero u hu) L hcol
    have hj := hDet u hu
    change δ ≤ |(fderiv ℝ f (u, 0)).det| at hj
    rw [h, abs_mul] at hj
    exact (div_le_iff₀ hC).2 (hj.trans (mul_le_mul_of_nonneg_left hL (abs_nonneg _)))
  · intro y
    let W : Set (FreeCoordinates r × FrameSpace) := e.symm ⁻¹' V
    have hbase (u : FreeCoordinates r) (hu : u ∈ U) : (u, (0 : FrameSpace)) ∈ W := hV u hu
    have hNull (u : FreeCoordinates r) (hu : u ∈ U) : (f (u, 0)).2 = 0 := (hzero u hu).eq_of_nhds
    refine (slicedMap_preimages_le f U W hbase hNull y).trans ?_
    refine (Function.Embedding.encard_le (t := V ∩ T ⁻¹' {(y, (0 : FrameSpace))}) ?_).trans (hFiber _)
    refine ⟨fun p => ⟨e.symm p.val, p.prop⟩, ?_⟩
    intro a b h
    exact Subtype.ext (e.symm.injective (congrArg Subtype.val h))

end PointFactor

end PaperI.NullSlice
