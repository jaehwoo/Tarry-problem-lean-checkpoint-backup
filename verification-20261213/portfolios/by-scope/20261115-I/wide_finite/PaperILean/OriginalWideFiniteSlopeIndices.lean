import PaperILean.FiniteSlopesWhole
import PaperILean.StrongAtlasSelectedJacobians

/-! Literal finite supplement row and column orders in degrees seven through nine. -/

namespace PaperI.WideRibbon

open PaperI.FiniteSlopes PaperI.StrongAtlas PaperI.StrongAtlasFixedInjectivity
open PaperI.StrongAtlasFixedQuotient (constantRow outputComplementEquiv)
open PaperI.StrongAtlasFixedQuotientInterfaces (zeroIndex nonconstantIndexEquiv)
open PaperI.StrongAtlasFixedQuotientAlgebra (Complement)
open PaperI.IteratedNormalFiltrationBasis (FullIndex)
open scoped BigOperators
noncomputable section

abbrev OrderedSlopeIndex (D : ℕ) :=
  Sigma fun w : Fin (2*D) => Fin (blockSize D (w.val+1))

theorem orderedSlope_block_col_length {D : ℕ} (hlo : 7≤D) (hhi : D≤9)
    (w : Fin (2*D)) : (blockCols D (w.val+1)).length = blockSize D (w.val+1) := by
  interval_cases D <;> fin_cases w <;> rfl

private def rowGood (D : ℕ) (a : Index) : Prop :=
  selectedRow false D a.1 a.2.1 a.2.2 ∧ a ≠ (0,0,0)

private instance (D : ℕ) (a : Index) : Decidable (rowGood D a) := by
  simp only [rowGood, selectedRow, graphBound, indexBound, Bool.false_eq_true, if_false]
  infer_instance

private def colGood (D : ℕ) (a : Index) : Prop :=
  a.1+a.2.1+a.2.2≤D ∧ a ≠ (0,0,0)

private instance (D : ℕ) (a : Index) : Decidable (colGood D a) := by
  unfold colGood
  infer_instance

private theorem rowOrder_good {D : ℕ} (hlo : 7≤D) (hhi : D≤9) :
     (rowOrder D).all (fun a => decide (rowGood D a)) = true := by
  interval_cases D <;> decide

private theorem colOrder_good {D : ℕ} (hlo : 7≤D) (hhi : D≤9) :
     (columnOrder D).all (fun a => decide (colGood D a)) = true := by
  interval_cases D <;> decide

private theorem blockRows_nodup {D : ℕ} (hlo : 7≤D) (hhi : D≤9)
    (w : Fin (2*D)) : (blockRows D (w.val+1)).Nodup := by
  interval_cases D <;> fin_cases w <;> decide

private theorem blockCols_nodup {D : ℕ} (hlo : 7≤D) (hhi : D≤9)
    (w : Fin (2*D)) : (blockCols D (w.val+1)).Nodup := by
  interval_cases D <;> fin_cases w <;> decide

def orderedSlope_row {D : ℕ} (i : OrderedSlopeIndex D) : Index :=
  blockRow D (i.1.val+1) i.2

def orderedSlope_col {D : ℕ} (i : OrderedSlopeIndex D) : Index :=
  blockCol D (i.1.val+1) i.2

private theorem orderedSlope_row_member {D : ℕ} (i : OrderedSlopeIndex D) :
    orderedSlope_row i ∈ blockRows D (i.1.val+1) := by
  have hb : i.2.val < (blockRows D (i.1.val+1)).length := i.2.isLt
  unfold orderedSlope_row blockRow literalRow
  rw [List.getD_eq_getElem _ _ hb]
  exact List.getElem_mem _

private theorem orderedSlope_col_member {D : ℕ} (hlo : 7≤D) (hhi : D≤9)
    (i : OrderedSlopeIndex D) : orderedSlope_col i ∈ blockCols D (i.1.val+1) := by
  have hb : i.2.val < (blockCols D (i.1.val+1)).length := by
    rw [orderedSlope_block_col_length hlo hhi i.1]
    exact i.2.isLt
  unfold orderedSlope_col blockCol literalCol
  rw [List.getD_eq_getElem _ _ hb]
  exact List.getElem_mem _

theorem orderedSlope_row_weight {D : ℕ} (i : OrderedSlopeIndex D) :
    weight (orderedSlope_row i) = i.1.val+1 :=
  beq_iff_eq.mp (List.mem_filter.mp (orderedSlope_row_member i)).2

theorem orderedSlope_col_weight {D : ℕ} (hlo : 7≤D) (hhi : D≤9)
    (i : OrderedSlopeIndex D) : weight (orderedSlope_col i) = i.1.val+1 :=
  beq_iff_eq.mp (List.mem_filter.mp (orderedSlope_col_member hlo hhi i)).2

private theorem orderedSlope_row_injective {D : ℕ} (hlo : 7≤D) (hhi : D≤9) :
    Function.Injective (orderedSlope_row (D:=D)) := by
  rintro ⟨w,i⟩ ⟨v,j⟩ h
  have hw : w = v := by
    apply Fin.ext
    have hEq := congrArg weight h
    rw [orderedSlope_row_weight, orderedSlope_row_weight] at hEq
    exact Nat.succ.inj hEq
  subst v
  have hi : i.val < (blockRows D (w.val+1)).length := i.isLt
  have hj : j.val < (blockRows D (w.val+1)).length := j.isLt
  simp only [orderedSlope_row, blockRow, literalRow, List.getD_eq_getElem _ _ hi,
    List.getD_eq_getElem _ _ hj] at h
  have he := (List.Nodup.getElem_inj_iff (blockRows_nodup hlo hhi w)).mp h
  cases Fin.ext he
  rfl

private theorem orderedSlope_col_injective {D : ℕ} (hlo : 7≤D) (hhi : D≤9) :
    Function.Injective (orderedSlope_col (D:=D)) := by
  rintro ⟨w,i⟩ ⟨v,j⟩ h
  have hw : w = v := by
    apply Fin.ext
    have hEq := congrArg weight h
    rw [orderedSlope_col_weight hlo hhi, orderedSlope_col_weight hlo hhi] at hEq
    exact Nat.succ.inj hEq
  subst v
  have hs := orderedSlope_block_col_length hlo hhi w
  have hi : i.val < (blockCols D (w.val+1)).length := by
    rw [hs]
    exact i.isLt
  have hj : j.val < (blockCols D (w.val+1)).length := by
    rw [hs]
    exact j.isLt
  simp only [orderedSlope_col, blockCol, literalCol, List.getD_eq_getElem _ _ hi,
    List.getD_eq_getElem _ _ hj] at h
  have he := (List.Nodup.getElem_inj_iff (blockCols_nodup hlo hhi w)).mp h
  cases Fin.ext he
  rfl

private theorem orderedSlope_card {D : ℕ} (hlo : 7≤D) (hhi : D≤9) :
    Fintype.card (OrderedSlopeIndex D) = dimension D := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  interval_cases D <;> decide

private def orderedSlopeRowMap {D : ℕ} (hlo : 7≤D) (hhi : D≤9)
    (i : OrderedSlopeIndex D) : RetainedRows false D := by
  let row := orderedSlope_row i
  have hr : rowGood D row := of_decide_eq_true
    (List.all_eq_true.mp (rowOrder_good hlo hhi) row
      (List.mem_filter.mp (orderedSlope_row_member i)).1)
  exact ⟨⟨row,hr.1⟩,fun h => hr.2 (congrArg Subtype.val h)⟩

private def orderedSlopeColMap {D : ℕ} (hlo : 7≤D) (hhi : D≤9)
    (i : OrderedSlopeIndex D) : Complement (FullIndex D) (zeroIndex D) := by
  let col := orderedSlope_col i
  have hc : colGood D col := of_decide_eq_true
    (List.all_eq_true.mp (colOrder_good hlo hhi) col
      (List.mem_filter.mp (orderedSlope_col_member hlo hhi i)).1)
  let e : Fin 3 → ℕ := ![col.1,col.2.1,col.2.2]
  have he : OneDivisionCoefficientBlock.exponentDegree e+2≤D+2 := by
    simpa [OneDivisionCoefficientBlock.exponentDegree, e, Fin.sum_univ_three, Nat.add_assoc] using
      Nat.add_le_add_right hc.1 2
  have hneq : (⟨e,he⟩ : FullIndex D) ≠ zeroIndex D := by
    intro h
    have h' := congrArg normalColumnIndex h
    exact hc.2 h'
  exact ⟨⟨e,he⟩,hneq⟩

def orderedSlopeRowEquiv {D : ℕ} (hlo : 7≤D) (hhi : D≤9) :
    OrderedSlopeIndex D ≃ RetainedRows false D := by
  classical
  let f := orderedSlopeRowMap hlo hhi
  refine Equiv.ofBijective f (Fintype.bijective_iff_injective_and_card _ |>.mpr ⟨?_,?_⟩)
  · intro i j h
    exact orderedSlope_row_injective hlo hhi (congrArg (fun v => v.val.val) h)
  · rw [orderedSlope_card hlo hhi, literal_strongAtlas_retained_count false D (by omega)]

def orderedSlopeColEquiv {D : ℕ} (hlo : 7≤D) (hhi : D≤9) :
    OrderedSlopeIndex D ≃ Complement (FullIndex D) (zeroIndex D) := by
  classical
  let f := orderedSlopeColMap hlo hhi
  refine Equiv.ofBijective f (Fintype.bijective_iff_injective_and_card _ |>.mpr ⟨?_,?_⟩)
  · intro i j h
    have hv := congrArg (fun v : Complement (FullIndex D) (zeroIndex D) => normalColumnIndex v.val) h
    exact orderedSlope_col_injective hlo hhi hv
  · rw [orderedSlope_card hlo hhi, ← card_monomialIndex D]
    exact Fintype.card_congr (nonconstantIndexEquiv D)

theorem orderedSlopeRowEquiv_val {D : ℕ} (hlo : 7≤D) (hhi : D≤9) (i : OrderedSlopeIndex D) :
    (orderedSlopeRowEquiv hlo hhi i).val.val = orderedSlope_row i := rfl

theorem orderedSlopeColEquiv_val {D : ℕ} (hlo : 7≤D) (hhi : D≤9) (i : OrderedSlopeIndex D) :
    normalColumnIndex (orderedSlopeColEquiv hlo hhi i).val = orderedSlope_col i := rfl

end
end PaperI.WideRibbon
