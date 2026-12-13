import PaperILean.VerticalRibbonGeometricIncidence
import PaperILean.VerticalRibbonTagMeasure
import PaperILean.VerticalRibbonSeedGrid

noncomputable section
namespace PaperI.VerticalRibbon

open Filter Set MeasureTheory OrderMSlice OrderMIncidence WideRibbon StrongAtlas
open scoped ENNReal

def verticalSeedOrder (k D : ℕ) (w : Bool) : ℕ := if w then 2*D else k

abbrev VerticalTag (k D : ℕ) (w : Bool) (M L : ℝ) :=
  ↥(WideRibbon.seedGrid (verticalSeedOrder k D w) M 1 L)

theorem verticalSeedOrder_pos {k D : ℕ} (hk : 10≤k) (hD : 6≤D) (w : Bool) :
    1≤verticalSeedOrder k D w := by
  cases w <;> simp [verticalSeedOrder] <;> omega

def VerticalGeometricIncidence.context {k m : ℕ} {hm : 2≤m} {hk : m+2≤k} {P W L : ℝ}
    {se wp pp sp ap hp : ℕ} (G : VerticalGeometricIncidence k m hm hk P W L se wp pp sp ap hp)
    (K : ℝ) (d N D : ℕ) (w : Bool) (e : ℝ) (hP : 0<P) : VerticalTagContext k m hm hk where
  W := W
  L := L
  K := K
  candidate := G.candidate
  candidate_measurable := G.candidate_measurable
  candidateArea := G.candidateArea
  candidateArea_upper := G.candidateArea_upper
  window := G.window
  window_measurable := G.window_measurable
  η := (P^pp)⁻¹
  δ := (P^d)⁻¹*verticalDetGain w (tD D) e
  Bstar := P^pp
  η_pos := inv_pos.mpr (pow_pos hP _)
  δ_pos := mul_pos (by positivity) (verticalDetGain_pos w (tD D) e)
  Nfib := N

def VerticalNativeAtlas.tagImage {k m D : ℕ} {w : Bool} {hm : 2≤m} {hk : m+2≤k}
    (A : VerticalNativeAtlas k D w) (T : VerticalTagContext k m hm hk) (hD : 6≤D) :
    Set (PhysicalCoordinates k) :=
  haarIncidence .null (rowIndex .null hm (by omega : m+1≤k)) ''
    wideTagIncidence _ (A.domain T hD) T.candidate T.window

theorem mem_vertical_tag_image {k m D : ℕ} {w : Bool} {hm : 2≤m} {hk : m+2≤k}
    (A : VerticalNativeAtlas k D w) (T : VerticalTagContext k m hm hk) (hD : 6≤D)
    (hk' : m+1≤k) (x : PhysicalCoordinates k) (g : Fin 6 → ℝ)
    (hxy : x.2=![g 4,g 5])
    (hRows : ∀ i, originalUpperCoefficientPullback x.1 g (rowIndex .null hm hk' i)=0)
    (hCan : (endpointHaarPair g).2∈T.candidate) (hWin : x.1∈T.window)
    (hMem : (splitCoefficients (rowIndex .null hm hk')
      (originalUpperCoefficientPullback x.1 g)).1∈A.domain T hD) :
    x∈A.tagImage T hD := by
  let r := rowIndex .null hm hk'
  let p := originalWideIncidenceParameter r x g
  have hSel := originalWideIncidenceParameter_selected r x g hxy hRows
  have hInc : haarIncidence .null r p=x := selectedFrame_reconstruction .null r x p hSel
  refine ⟨p,⟨hMem,hCan,?_⟩,hInc⟩
  rwa [hInc]

theorem vertical_tag_count {k D : ℕ} (hk : 10≤k) (hD : 6≤D) (w : Bool) (se : ℕ)
    {P W L : ℝ} (hP : 2≤P) (hW : 0<W) (hL : 1≤L) (hWL : W≤L) :
    let J := verticalSeedOrder k D w
    (Fintype.card (VerticalTag k D w (P^se*(L/W)) L):ℝ) ≤
      P^((se+3)*J)*L^(2*(J:ℝ)-1)*(L/W)^(J:ℝ) := by
  dsimp only
  let J := verticalSeedOrder k D w
  have hJ := verticalSeedOrder_pos hk hD w
  have hP0 : 0<P := by linarith
  have hM : 1≤P^se := one_le_pow₀ (by linarith)
  have hA : 2*(P^se/1)+3≤P^(se+3) := by
    rw [div_one,pow_add]
    have h8 : (8:ℝ)≤P^3 :=
      (show (8:ℝ)=2^3 by norm_num).trans_le (pow_le_pow_left₀ (by norm_num) hP _)
    nlinarith only [hM,mul_le_mul_of_nonneg_left h8 (pow_nonneg hP0.le se)]
  have hExp : (2*(J:ℝ)-1) = ((2*J-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 1≤2*J)]
    push_cast
    rfl
  rw [hExp,Real.rpow_natCast,Real.rpow_natCast,pow_mul]
  have hCount := vertical_seed_grid_card hJ hL hW hWL (M:=P^se) (by positivity) (c:=1) (by norm_num)
  rw [show Fintype.card (VerticalTag k D w (P^se*(L/W)) L) =
    (WideRibbon.seedGrid J (P^se*(L/W)) 1 L).card from Fintype.card_coe _]
  exact hCount.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hA _) (by positivity)) (by positivity))

end PaperI.VerticalRibbon
