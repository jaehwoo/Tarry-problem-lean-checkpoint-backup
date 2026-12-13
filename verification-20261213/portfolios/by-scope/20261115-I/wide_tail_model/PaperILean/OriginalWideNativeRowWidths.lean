import PaperILean.OriginalWideRibbonNativeReadout
import PaperILean.OriginalWideRibbonWidthProducts
import PaperILean.NullSliceNativeAtlases

/-! Width factors for the literal ordinary parent output coordinates. -/

namespace PaperI.WideRibbon

open StrongAtlas StrongAtlasFixedInjectivity NullSlice
open DifferentiationCoefficientChange (HIndex)
noncomputable section

def boundedNativeWidth (w H : ℝ) (i j : ℕ) : ℝ :=
  w^(-(i:ℝ))*H^(-(j:ℝ))

def parentNativeWidth (w H : ℝ) (i j : ℕ) : ℝ :=
  w^(-(i:ℝ)+1)*H^(-(j:ℝ)+(if i=0 then 1 else 0))

def graphNativeWidth (w H : ℝ) (i j : ℕ) : ℝ :=
  if i≤1 then 1 else w^(2-(i:ℝ))*H^(-(j:ℝ))

def baseSelectedRowWidth (w H : ℝ) (a : ℕ × ℕ × ℕ) : ℝ :=
  if a.1=0 then parentNativeWidth w H a.2.1 a.2.2
  else if a.1=1 then graphNativeWidth w H a.2.1 a.2.2
  else boundedNativeWidth w H a.2.1 a.2.2

def liftedSelectedRowWidth (w H : ℝ) (a : ℕ × ℕ × ℕ) : ℝ :=
  if a.1=1 then graphNativeWidth w H a.2.1 a.2.2
  else boundedNativeWidth w H a.2.1 a.2.2

def lowerNativeRowWidth {k r : ℕ} (w H : ℝ) (a : HIndex k r) : ℝ :=
  if a.val 0=0 then parentNativeWidth w H (a.val 1) (a.val 2)
  else boundedNativeWidth w H (a.val 1) (a.val 2)

def baseWideRowWidth (k : ℕ) (hD : 6≤k) (w H : ℝ) (a : MonomialIndex k) : ℝ :=
  baseSelectedRowWidth w H ((baseWideRows k hD) a).val.val

def liftedWideRowWidth (k r : ℕ) (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r)
    (w H : ℝ) (a : MonomialIndex k) : ℝ :=
  Sum.elim (fun row => liftedSelectedRowWidth w H row.val) (lowerNativeRowWidth w H)
    ((liftedWideRows k r hr hrk hD) a)

theorem baseWideRowWidth_at_selected {k : ℕ} (hD : 6≤k) (w H : ℝ) (a : RetainedRows false k) :
    baseWideRowWidth k hD w H ((baseWideRows k hD).symm a) = baseSelectedRowWidth w H a.val.val := by
  rw [baseWideRowWidth,Equiv.apply_symm_apply]

theorem liftedWideRowWidth_at_selected {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r)
    (w H : ℝ) (a : SelectedRow false (k-r)) :
    liftedWideRowWidth k r hr hrk hD w H ((liftedWideRows k r hr hrk hD).symm (.inl a)) =
      liftedSelectedRowWidth w H a.val := by
  rw [liftedWideRowWidth,Equiv.apply_symm_apply]
  rfl

theorem liftedWideRowWidth_at_lower {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r)
    (w H : ℝ) (a : HIndex k r) :
    liftedWideRowWidth k r hr hrk hD w H ((liftedWideRows k r hr hrk hD).symm (.inr a)) =
      lowerNativeRowWidth w H a := by
  rw [liftedWideRowWidth,Equiv.apply_symm_apply]
  rfl

theorem baseWideRowWidth_nonneg {k : ℕ} (hD : 6≤k) {w H : ℝ} (hw : 0≤w) (hH : 0≤H)
    (a : MonomialIndex k) : 0≤baseWideRowWidth k hD w H a := by
  unfold baseWideRowWidth baseSelectedRowWidth
  split
  · unfold parentNativeWidth
    positivity
  · split
    · unfold graphNativeWidth
      split <;> positivity
    · unfold boundedNativeWidth
      positivity

theorem liftedWideRowWidth_nonneg {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r)
    {w H : ℝ} (hw : 0≤w) (hH : 0≤H) (a : MonomialIndex k) :
    0≤liftedWideRowWidth k r hr hrk hD w H a := by
  unfold liftedWideRowWidth
  cases liftedWideRows k r hr hrk hD a with
  | inl a =>
      change 0≤liftedSelectedRowWidth w H a.val
      unfold liftedSelectedRowWidth
      split
      · unfold graphNativeWidth
        split <;> positivity
      · unfold boundedNativeWidth
        positivity
  | inr a =>
      change 0≤lowerNativeRowWidth w H a
      unfold lowerNativeRowWidth
      split
      · unfold parentNativeWidth
        positivity
      · unfold boundedNativeWidth
        positivity

theorem baseWideRowWidth_at_graph {k : ℕ} (hD : 6≤k) (w H : ℝ) (a : GraphRows false k) :
    baseWideRowWidth k hD w H (baseWideGraphSlots k hD a) =
      graphNativeWidth w H a.val.val.2.1 a.val.val.2.2 := by
  unfold baseWideRowWidth
  change baseSelectedRowWidth w H
    (((baseWideRows k hD) ((baseWideRows k hD).symm _)).val.val) = _
  rw [Equiv.apply_symm_apply]
  change baseSelectedRowWidth w H a.val.val = _
  simp [baseSelectedRowWidth,a.property]

theorem liftedWideRowWidth_at_graph {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r)
    (w H : ℝ) (a : GraphRows false (k-r)) :
    liftedWideRowWidth k r hr hrk hD w H (liftedWideGraphSlots k r hr hrk hD a) =
      graphNativeWidth w H a.val.val.2.1 a.val.val.2.2 := by
  have he : liftedWideGraphSlots k r hr hrk hD a =
      (liftedWideRows k r hr hrk hD).symm (.inl a.val) := by
    unfold liftedWideGraphSlots liftedWideRows
    simp [Equiv.symm_trans_apply,Equiv.sumCongr_symm,Equiv.sumCongr_apply]
  rw [he,liftedWideRowWidth_at_selected]
  simp [liftedSelectedRowWidth,a.property]

private theorem widePhysicalGraph_row_low {D : ℕ} (hD : 6≤D) (a : Fin 4) :
    ((widePhysicalGraphRows D hD) a).val.val.2.1≤1 := by
  have h := widePhysicalGraphRow_restored hD a
  unfold restoreWideGraphRow at h
  have h' := of_decide_eq_true h
  simpa [graphIndex,(rowExponent_coordinates _ _).1] using h'

theorem baseWideRowWidth_physical {k : ℕ} (hD : 6≤k) (w H : ℝ) (a : Fin 4) :
    baseWideRowWidth k hD w H (baseWideGraphSlots k hD (widePhysicalGraphRows k hD a))=1 := by
  rw [baseWideRowWidth_at_graph,graphNativeWidth,if_pos (widePhysicalGraph_row_low hD a)]

theorem liftedWideRowWidth_physical {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r)
    (w H : ℝ) (a : Fin 4) :
    liftedWideRowWidth k r hr hrk hD w H (liftedWideGraphSlots k r hr hrk hD (widePhysicalGraphRows (k-r) hD a))=1 := by
  rw [liftedWideRowWidth_at_graph,graphNativeWidth,if_pos (widePhysicalGraph_row_low hD a)]

end
end PaperI.WideRibbon
