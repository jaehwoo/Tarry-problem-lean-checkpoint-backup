import PaperILean.Nov17GaussVolumeScalarWidths
import PaperILean.Nov17GaussVolumeAssignment

/-! Actual atlas endpoint transferred to the one fixed native tag, with all
retained input and output coordinates and the exact derivative. -/

noncomputable section
namespace PaperI.GaussVolume

open Filter Set MeasureTheory GaussAtlas GaussWidths StrongAtlas StrongAtlasActualConstantColumn
open NormalFiltrationComplete OrderMSlice OrderMIncidence CollarNet
open StrongAtlasFixedQuotientAlgebra (zeroInsert)
open StrongAtlasFixedQuotientInterfaces (zeroIndex)
open ParentLift (coefficientsInDegree)
open scoped Topology

theorem GaussNativeEndpointChart.long_mem_native_tag {k m : ℕ} (hk : 6≤k) (hm : 2≤m) {hmk : m≤k/2}
    {H B Q L W c ε ρ : ℝ} {dir : Fin 4} {Γ : ℝ→ℝ} {s₀ : ℝ}
    (Lpos : 0<L) (Wpos : 0<W) (J : CoefficientSpace k) (N width : ℝ)
    (hReg : regularGaussPhase k (m-1) (stoppedAtlasCoefficients k J))
    (hRows : ∀ i, J (rowIndex .gauss hm (by omega : m+1≤k) i)=0)
    (hNorm : coefficientEuclideanNorm J≤N)
    {F₀ : FullCoefficients k}
    (T : GaussNativeEndpointChart k m hmk F₀ (coefficientsInDegree k J) H B Q L W c ε ρ)
    (hLong : GaussianLongRounded Q L W c B ε dir Γ s₀ (by omega) T.data)
    (hGraph : let n := gaussOrder k m hmk
      let hn : n.val≠0 := by dsimp [n,gaussOrder]; omega
      let hg : 2≤k-2*n.val := by dsimp [n,gaussOrder]; omega
      ∀ i : RetainedRows k T.w, i.val.1.val=m-1 →
        |actualRestoredGaussOutput (m:=m) n hn hg T.w T.data T.reference (coefficientsInDegree k J) i|≤width)
    (hScalar : ∀ r≤k, ∀ i j, i+j≤2*k →
      GaussScalarWidthAt r i j width L W (spatialTaylorCoeff i j (fun t =>
        gaussScalarInSeed r (selectedPhysicalGraph k (m-1)) (selectedGaussInverse k (m-1))
          (fixedGaussSeed k (2*k) T.data) (stoppedAtlasCoefficients k J,t)))) :
    ∃ tag : NativeTag (chartCatalogue k (by omega) T.w Q L W c B ε),
      let hk' : m+1≤k := by omega
      let r := rowIndex .gauss hm hk'
      (splitCoefficients r J).1∈gaussFixedTagDomain hm hk' hmk T.w tag.val tag.reference width ρ N L W := by
  let n := gaussOrder k m hmk
  let hn : 1≤n.val := by dsimp [n,gaussOrder]; omega
  let hg : 2≤k-2*n.val := by dsimp [n,gaussOrder]; omega
  let hdeg : n.val+2≤k := by dsimp [n,gaussOrder]; omega
  let hk' : m+1≤k := by omega
  let r := rowIndex .gauss hm hk'
  let u := (splitCoefficients r J).1
  let a := coefficientsInDegree k J
  obtain ⟨hZero,hPhase⟩ := gaussFreePhase_exact_at_rows hm hk' J hRows
  have hReg' : regularGaussPhase k (m-1) (zeroInsert (zeroIndex k) a) := by
    rwa [← stoppedAtlasCoefficients_apply]
  obtain ⟨tag,hRef,hGerm⟩ := T.long_tag hk hm hReg' hLong
  refine ⟨tag,?_⟩
  have hU : u∈gaussRegularFreeSet hm hk' := by
    change regularGaussPhase k (m-1) (gaussFreePhase hm hk' u)
    rwa [hPhase]
  have hD := (actualGaussOutput_contDiffAt_regular (m:=m) T.w T.data
    (finiteGaussStripCatalogue_centered (T.catalogue (by omega))) a hReg').differentiableAt le_rfl
  have hJac := gridSeedPrefix_preserves_sliceJacobian (m:=m) n hn hdeg hg a T.reference T.data tag.val T.w
    hReg'.1 hD hGerm
  have hVal : actualGaussOutput k m T.w T.data a=actualGaussOutput k m T.w tag.val a := hGerm.eq_of_nhds
  apply gaussFixedTagDomain_of_sliced_det_rows hm hk' hmk T.w tag.val tag.reference width ρ N L W u
    tag.centered hU (by rwa [hZero])
  · change ρ≤|atlasDet _ (actualGaussSliceJacobian (m:=m) n hn hdeg hg T.w
        (coefficientsInDegree k (zeroNormal r u)) tag.val tag.reference)|
    rw [hZero,hRef,←hJac]
    exact T.determinant hm
  · apply gaussVolumeBoxOnFree_of_restored_rows hm hk' hmk T.w tag.val tag.reference width L W u
    dsimp only
    intro i
    change |actualRestoredGaussOutput (m:=m) n (by omega) hg T.w tag.val tag.reference
        (coefficientsInDegree k (zeroNormal r u)) i.val|≤gaussPhysicalWidth m i.val.val.1.val
      (rowPair T.w i.val.val).1 (rowPair T.w i.val.val).2 width L W
    rw [hZero,hRef]
    have hRest : actualRestoredGaussOutput (m:=m) n (by omega) hg T.w tag.val T.reference a =
        actualRestoredGaussOutput (m:=m) n (by omega) hg T.w T.data T.reference a := by
      unfold actualRestoredGaussOutput
      simp only [Function.comp_apply,← hVal]
    rw [hRest]
    by_cases hi : i.val.val.1.val=m-1
    · simpa only [gaussPhysicalWidth,hi,if_true] using hGraph i.val hi
    · rw [actualRestoredGaussOutput_scalar_row T.w n rfl _ hg T.data T.reference a i.val hi,
        ← stoppedAtlasCoefficients_apply]
      have hPair := rowPair_bounds T.w i.val.val
      have hOrd : i.val.val.1.val≤k := by have := i.val.val.1.isLt; omega
      have hp : (rowPair T.w i.val.val).1+(rowPair T.w i.val.val).2≤2*k := by
        by_cases hw : T.w=true
        · rw [if_pos hw] at hPair
          omega
        · rw [if_neg hw] at hPair
          omega
      exact (hScalar _ hOrd _ _ hp).le_radius Lpos Wpos hi

end PaperI.GaussVolume
