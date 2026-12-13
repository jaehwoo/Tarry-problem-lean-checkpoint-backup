import PaperILean.VerticalRibbonVolumeAssembly
import PaperILean.VerticalRibbonVolumeConstants
import PaperILean.Nov17VerticalOrdinaryNativeProducts
import PaperILean.VerticalRibbonWeightedNativeProduct

noncomputable section
namespace PaperI.VerticalRibbon

open Set MeasureTheory OrderMSlice OrderMIncidence WideRibbon StrongAtlas
open scoped BigOperators ENNReal

theorem vertical_tag_box_bound {k m D : ℕ} (hDegree : D=k-m+2) (hk : 10≤k)
    (hm : 2≤m) (hkm : 2*m≤k) (hk' : m+2≤k) (hk'' : m+1≤k)
    (hD : 6≤D) (w : Bool) (T : VerticalTagContext k m hm hk')
    (A : VerticalNativeAtlas k D w) {P e : ℝ} (bp : ℕ)
    (hL : 0≤T.L) (hW : 0≤T.W) (hP : 0≤P) (hK : 0≤T.K)
    (hCap : (2*T.K)^(dimension k-4)≤P^bp)
    (hRows : ∀ a, 0≤A.rowWidth a)
    (hNorm : ∀ i, A.rowWidth (A.slots (verticalPhysicalGraphRow w D hD i))=1)
    (hProd : (∏ a, A.rowWidth a) = verticalScalarBoxScale k m w T.L T.W *
      (if w then (1+|e|)^(SurfaceExponentMargins.sigma D) else 1)) :
    volume (A.box T hD) ≤ ENNReal.ofReal
      (P^bp*verticalScalarBoxScale k m w T.L T.W*verticalDetGain w (tD D) e) := by
  have h := (verticalOutputBox_measure (rowIndex .null hm hk'') hD A.slots T.K A.rowWidth
    hK hRows hNorm).2
  change volume (A.box T hD)=_ at h
  rw [card_freeIndex,hProd] at h
  rw [h]
  apply ENNReal.ofReal_le_ofReal
  have hGain := vertical_graph_width_gain hk hm hkm w e
  rw [← hDegree] at hGain
  have hQ : 0≤verticalScalarBoxScale k m w T.L T.W := by
    unfold verticalScalarBoxScale
    split <;> positivity
  rw [mul_assoc]
  gcongr

end PaperI.VerticalRibbon
