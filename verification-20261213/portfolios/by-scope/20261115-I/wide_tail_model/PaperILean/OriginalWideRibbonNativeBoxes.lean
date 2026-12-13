import PaperILean.OriginalWideRibbonNativeBoxRows
import PaperILean.OriginalWideNativeRowProduct

/-! The same output boxes are used in the positive determinant domain and
in coefficient integration. Their side products are exactly the native
ordinary scalar and curvature products. -/

noncomputable section
namespace PaperI.WideRibbon
open Set MeasureTheory Filter NullSlice OrderMSlice OrderMIncidence MvPolynomial
open StrongAtlas StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open ParentLift DerivativeAtlasClosure
open scoped Topology ENNReal BigOperators

def wideOutputBox {k D : ℕ} (r : Fin 4 ↪ MonomialIndex k) (hD : 6≤D)
    (j : GraphRows false D ↪ MonomialIndex k) (K : ℝ) (b : MonomialIndex k → ℝ) :
    Set (FreeCoordinates r) :=
  symmetricOutputBox (fun i => K*b (freePlacement r ((widePhysicalGraphRows D hD).trans j) i).val)

theorem wideOutputBox_measurable {k D : ℕ} (r : Fin 4 ↪ MonomialIndex k) (hD : 6≤D)
    (j : GraphRows false D ↪ MonomialIndex k) (K : ℝ) (b : MonomialIndex k → ℝ) :
    MeasurableSet (wideOutputBox r hD j K b) := symmetricOutputBox_measurable _

theorem tagSlicedOutput_mem_wideOutputBox {k m D : ℕ}
    (hm : 2≤m) (hk : m+1≤k) (hD : 6≤D)
    (raw : CoefficientSpace k → CoefficientSpace k) (j : GraphRows false D ↪ MonomialIndex k)
    (P : SeedPolynomial) (K : ℝ) (b : MonomialIndex k → ℝ)
    (u : FreeCoordinates (rowIndex .null hm hk))
    (h : ∀ q, |changeGraphOutput j (wideGraphRowMatrix P) (raw (zeroNormal _ u)) q|≤K*b q) :
    tagSlicedOutput hm hk hD raw j P u ∈ wideOutputBox (rowIndex .null hm hk) hD j K b := by
  apply mem_symmetricOutputBox.mpr
  intro i
  change |((splitCoefficients (rowIndex .null hm hk)) (wideOutputChange hD
    (rowIndex .null hm hk) j P (raw (zeroNormal _ u)))).1 i| ≤ _
  rw [wide_slice_output_index]
  exact h _

theorem baseWideOutputBox_volume {k : ℕ} (hk : 3≤k) (hD : 6≤k) {K w H : ℝ}
    (hK : 0≤K) (hw : 0≤w) (hH : 0≤H) :
    let r := rowIndex .null (by decide : 2≤2) hk
    let j := baseWideGraphSlots k hD
    let b := baseWideRowWidth k hD w H
    volume (wideOutputBox r hD j K b) =
      ENNReal.ofReal ((2*K)^(Fintype.card (FreeIndex r))*
        (scalarWidthProduct k 2 w H*curvatureWidthProduct k w H)) := by
  dsimp only
  let r := rowIndex .null (by decide : 2≤2) hk
  let j := baseWideGraphSlots k hD
  let b := baseWideRowWidth k hD w H
  have h := (actual_wide_output_box_volume r ((widePhysicalGraphRows k hD).trans j) K hK b
    (baseWideRowWidth_nonneg hD hw hH) (baseWideRowWidth_physical hD w H)).2
  change volume (wideOutputBox r hD j K b)=_
  calc
    _ = ENNReal.ofReal ((2*K)^(Fintype.card (FreeIndex r))*(∏ i,b i)) := h
    _ = _ := by dsimp only [b]; rw [baseWideRowWidth_product hD w H]

theorem liftedWideOutputBox_volume {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r)
    (hk : r+2+1≤k) {K w H : ℝ} (hK : 0≤K) (hw : 0≤w) (hH : 0≤H) :
    let p := rowIndex .null (show 2≤r+2 by omega) hk
    let j := liftedWideGraphSlots k r hr hrk hD
    let b := liftedWideRowWidth k r hr hrk hD w H
    volume (wideOutputBox p hD j K b) =
      ENNReal.ofReal ((2*K)^(Fintype.card (FreeIndex p))*
        (scalarWidthProduct k (r+2) w H*curvatureWidthProduct (k-r) w H)) := by
  dsimp only
  let p := rowIndex .null (show 2≤r+2 by omega) hk
  let j := liftedWideGraphSlots k r hr hrk hD
  let b := liftedWideRowWidth k r hr hrk hD w H
  have h := (actual_wide_output_box_volume p ((widePhysicalGraphRows (k-r) hD).trans j) K hK b
    (liftedWideRowWidth_nonneg hr hrk hD hw hH) (liftedWideRowWidth_physical hr hrk hD w H)).2
  change volume (wideOutputBox p hD j K b)=_
  calc
    _ = ENNReal.ofReal ((2*K)^(Fintype.card (FreeIndex p))*(∏ i,b i)) := h
    _ = _ := by dsimp only [b]; rw [liftedWideRowWidth_product hr hrk hD w H]

end PaperI.WideRibbon
