import PaperILean.VerticalRibbonFixedTag
import PaperILean.VerticalRibbonScalarReadout
import PaperILean.OriginalWideRibbonOutputBox

noncomputable section
namespace PaperI.VerticalRibbon

open Filter Set MeasureTheory Matrix MvPolynomial OrderMIncidence OrderMSlice
open StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity StrongAtlas NullSlice WideRibbon
open DifferentiationCoefficientChange (HIndex)
open scoped Topology ENNReal BigOperators

def boundedVerticalWidth (L W : ℝ) (i j : ℕ) : ℝ :=
  L^(-(i:ℝ))*W^(-(j:ℝ))

def parentVerticalWidth (L W : ℝ) (i j : ℕ) : ℝ :=
  if j=0 then L^(2-(i:ℝ)) else L^(-(i:ℝ))*W^(1-(j:ℝ))

def graphVerticalWidth (w : Bool) (D : ℕ) (L W e : ℝ) (i j : ℕ) : ℝ :=
  if i+j≤D-2 then 1
  else if w then (1+|e|)^i
  else L^(-(i:ℝ))*W^(2-(j:ℝ))

def baseVerticalRowWidth (w : Bool) (k : ℕ) (hD : 6≤k) (L W e : ℝ)
    (a : MonomialIndex k) : ℝ :=
  let (n,i,j) := ((baseVerticalRows w k hD) a).val.val
  if n=0 then parentVerticalWidth L W i j
  else if n=1 then graphVerticalWidth w k L W e i j
  else boundedVerticalWidth L W i j

def liftedVerticalRowWidth (w : Bool) (k r : ℕ) (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r)
    (L W e : ℝ) (a : MonomialIndex k) : ℝ :=
  match (liftedVerticalRows w k r hr hrk hD) a with
  | .inl row =>
    let (n,i,j) := row.val
    if n=1 then graphVerticalWidth w (k-r) L W e i j else boundedVerticalWidth L W i j
  | .inr row =>
    if row.val 0=0 then parentVerticalWidth L W (row.val 1) (row.val 2)
    else boundedVerticalWidth L W (row.val 1) (row.val 2)

theorem baseVerticalRowWidth_at_graph {k : ℕ} {w : Bool} (hD : 6≤k) (L W e : ℝ)
    (a : GraphRows w k) :
    baseVerticalRowWidth w k hD L W e (baseVerticalGraphSlots w k hD a) =
      graphVerticalWidth w k L W e a.val.val.2.1 a.val.val.2.2 := by
  unfold baseVerticalRowWidth
  change (let (n,i,j) := ((baseVerticalRows w k hD)
    ((baseVerticalRows w k hD).symm _)).val.val
    if n=0 then parentVerticalWidth L W i j
    else if n=1 then graphVerticalWidth w k L W e i j else boundedVerticalWidth L W i j) = _
  rw [Equiv.apply_symm_apply]
  change (if a.val.val.1=0 then _ else if a.val.val.1=1 then _ else _) = _
  simp [a.property] <;> rfl

theorem liftedVerticalRowWidth_at_graph {k r : ℕ} {w : Bool} (hr : 1≤r) (hrk : r≤k)
    (hD : 6≤k-r) (L W e : ℝ) (a : GraphRows w (k-r)) :
    liftedVerticalRowWidth w k r hr hrk hD L W e (liftedVerticalGraphSlots w k r hr hrk hD a) =
      graphVerticalWidth w (k-r) L W e a.val.val.2.1 a.val.val.2.2 := by
  have he : liftedVerticalGraphSlots w k r hr hrk hD a =
      (liftedVerticalRows w k r hr hrk hD).symm (.inl a.val) := by
    unfold liftedVerticalGraphSlots liftedVerticalRows
    simp [Equiv.symm_trans_apply,Equiv.sumCongr_symm,Equiv.sumCongr_apply]
  rw [he,liftedVerticalRowWidth,Equiv.apply_symm_apply]
  change (if a.val.val.1=1 then _ else _) = _
  simp [a.property]

theorem verticalPhysicalGraph_order {D : ℕ} {w : Bool} (hD : 6≤D) (i : Fin 4) :
    let a := verticalPhysicalGraphRow w D hD i
    a.val.val.2.1 + a.val.val.2.2 ≤ D-2 := by
  have h := of_decide_eq_true (verticalPhysicalGraphRow_restored (w:=w) hD i)
  have he := (rowExponent_coordinates
    (verticalPhysicalGraphRow w D hD i).val.val.2.2
    (verticalPhysicalGraphRow w D hD i).val.val.2.1)
  simpa only [verticalGraphIndex,he.1,he.2,add_comm] using h

theorem baseVerticalRowWidth_physical {k : ℕ} {w : Bool} (hD : 6≤k) (L W e : ℝ) (a : Fin 4) :
    baseVerticalRowWidth w k hD L W e (baseVerticalGraphSlots w k hD (verticalPhysicalGraphRow w k hD a))=1 := by
  rw [baseVerticalRowWidth_at_graph,graphVerticalWidth,if_pos (verticalPhysicalGraph_order hD a)]

theorem liftedVerticalRowWidth_physical {k r : ℕ} {w : Bool} (hr : 1≤r) (hrk : r≤k)
    (hD : 6≤k-r) (L W e : ℝ) (a : Fin 4) :
    liftedVerticalRowWidth w k r hr hrk hD L W e
      (liftedVerticalGraphSlots w k r hr hrk hD (verticalPhysicalGraphRow w (k-r) hD a))=1 := by
  rw [liftedVerticalRowWidth_at_graph,graphVerticalWidth,if_pos (verticalPhysicalGraph_order hD a)]

theorem baseVerticalRowWidth_nonneg {k : ℕ} (w : Bool) (hD : 6≤k) {L W : ℝ}
    (hL : 0≤L) (hW : 0≤W) (e : ℝ) (a : MonomialIndex k) :
    0≤baseVerticalRowWidth w k hD L W e a := by
  unfold baseVerticalRowWidth
  dsimp only
  unfold parentVerticalWidth graphVerticalWidth boundedVerticalWidth
  repeat' split <;> positivity

theorem liftedVerticalRowWidth_nonneg {k r : ℕ} (w : Bool) (hr : 1≤r) (hrk : r≤k)
    (hD : 6≤k-r) {L W : ℝ} (hL : 0≤L) (hW : 0≤W) (e : ℝ) (a : MonomialIndex k) :
    0≤liftedVerticalRowWidth w k r hr hrk hD L W e a := by
  unfold liftedVerticalRowWidth
  split <;> (simp only [parentVerticalWidth,graphVerticalWidth,boundedVerticalWidth]; repeat' split <;> positivity)

def verticalOutputBox {k D : ℕ} {w : Bool} (r : Fin 4 ↪ MonomialIndex k) (hD : 6≤D)
    (j : GraphRows w D ↪ MonomialIndex k) (K : ℝ) (b : MonomialIndex k → ℝ) :
    Set (FreeCoordinates r) :=
  symmetricOutputBox (fun i => K*b (freePlacement r ((verticalPhysicalGraphRows w D hD).trans j) i).val)

theorem verticalOutputBox_measure {k D : ℕ} {w : Bool} (r : Fin 4 ↪ MonomialIndex k)
    (hD : 6≤D) (j : GraphRows w D ↪ MonomialIndex k) (K : ℝ) (b : MonomialIndex k → ℝ)
    (hK : 0≤K) (hb : ∀ i, 0≤b i) (hNorm : ∀ a, b (j (verticalPhysicalGraphRow w D hD a))=1) :
    MeasurableSet (verticalOutputBox r hD j K b) ∧
      volume (verticalOutputBox r hD j K b) =
        ENNReal.ofReal ((2*K)^(Fintype.card (FreeIndex r)) * (∏ i, b i)) :=
  actual_wide_output_box_volume r ((verticalPhysicalGraphRows w D hD).trans j) K hK b hb hNorm

theorem verticalTagSlicedOutput_mem_outputBox {k m D : ℕ} {w : Bool}
    (hm : 2≤m) (hk : m+1≤k) (hD : 6≤D)
    (raw : CoefficientSpace k → CoefficientSpace k) (j : GraphRows w D ↪ MonomialIndex k)
    (A : Matrix (GraphRows w D) (GraphRows w D) ℝ) (K : ℝ) (b : MonomialIndex k → ℝ)
    (u : FreeCoordinates (rowIndex .null hm hk))
    (h : ∀ q, |changeGraphOutput j A (raw (zeroNormal _ u)) q|≤K*b q) :
    verticalTagSlicedOutput hm hk hD raw j A u ∈ verticalOutputBox (rowIndex .null hm hk) hD j K b := by
  apply mem_symmetricOutputBox.mpr
  intro i
  exact h (freePlacement (rowIndex .null hm hk) ((verticalPhysicalGraphRows w D hD).trans j) i).val

end PaperI.VerticalRibbon
