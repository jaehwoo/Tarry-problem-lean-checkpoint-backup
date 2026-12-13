import PaperILean.OriginalWideNativeRowWidths
import PaperILean.StrongAtlasLiteralCounts

/-! The width products on the literal base and lifted ordinary row types. -/

namespace PaperI.WideRibbon

open StrongAtlas StrongAtlasFixedInjectivity StrongAtlasFixedQuotientInterfaces
open StrongAtlasFixedQuotient (constantRow)
open StrongAtlasOutputCount DerivativeAtlasLayerIndex
open scoped BigOperators
noncomputable section

local instance (d : ℕ) : Fintype (BoundIndex false d) :=
  Fintype.ofEquiv _ (ordinaryIndexEquiv d).symm

local instance (d : ℕ) : Fintype (GraphIndex false d) :=
  Fintype.ofEquiv _ (ordinaryGraphEquiv d).symm

local instance (d : ℕ) : Fintype (TaggedRows false d) := by
  unfold TaggedRows
  infer_instance

private theorem boundIndexProduct (d : ℕ) (f : ℕ×ℕ → ℝ) :
    (∏ a : BoundIndex false d, f a.val) = ∏ a ∈ ordinaryRows d, f a :=
  (Finset.prod_subtype _ (fun a => ordinary_rows_match_atlas (d:=d) (i:=a.1) (j:=a.2)) f).symm

private theorem ordinaryBoundedNativeProduct (d : ℕ) (w H : ℝ) :
    (∏ a : BoundIndex false d, boundedNativeWidth w H a.val.1 a.val.2) =
      boundedWidthProduct (ordinaryRows d) w H :=
  boundIndexProduct d (fun a => boundedNativeWidth w H a.1 a.2)

private theorem graphIndexProduct (d : ℕ) (w H : ℝ) :
    (∏ a : GraphIndex false d, graphNativeWidth w H a.val.1 a.val.2) = curvatureWidthProduct d w H := by
  rw [← Finset.prod_subtype (ordinaryGraphRows d)
    (fun a => graph_rows_match_atlas (D:=d) (i:=a.1) (j:=a.2))
    (fun a => graphNativeWidth w H a.1 a.2)]
  rw [curvatureWidthProduct,curvatureGraphRows,Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro a _
  by_cases ha : 2 ≤ a.1
  · simp [graphNativeWidth,ha,show ¬ a.1≤1 by omega]
  · simp [graphNativeWidth,ha,show a.1≤1 by omega]

private theorem selectedRowWidthProduct (d : ℕ) (w H : ℝ) (top : ℕ×ℕ → ℝ) :
    (∏ a : SelectedRow false d,
      if a.val.1=0 then top a.val.2 else liftedSelectedRowWidth w H a.val) =
      (∏ a ∈ ordinaryRows d, top a) * boundedWidthProduct (ordinaryRows (d-3)) w H *
        curvatureWidthProduct d w H *
        (∏ j ∈ Finset.Icc 3 (d/2), boundedWidthProduct (ordinaryRows (d-2*j)) w H) := by
  let f : SelectedRow false d → ℝ := fun a =>
    if a.val.1=0 then top a.val.2 else liftedSelectedRowWidth w H a.val
  let g : TaggedRows false d → ℝ
    | .inl a => top a.val
    | .inr (.inl a) => boundedNativeWidth w H a.val.1 a.val.2
    | .inr (.inr (.inl a)) => graphNativeWidth w H a.val.1 a.val.2
    | .inr (.inr (.inr a)) => boundedNativeWidth w H a.2.val.1 a.2.val.2
  have hE : ∀ a, g a = f ((selectedTaggedEquiv false d).symm a) := by
    intro a
    change g a = f (taggedToSelected false d a)
    rcases a with a | (a | (a | ⟨j,a⟩))
    · simp [g,f,taggedToSelected]
    · simp [g,f,taggedToSelected,liftedSelectedRowWidth]
    · simp [g,f,taggedToSelected,liftedSelectedRowWidth]
    · have hj := (Finset.mem_Icc.mp j.property).1
      simp [g,f,taggedToSelected,liftedSelectedRowWidth,show j.val≠0 by omega,show j.val≠1 by omega]
  change (∏ a, f a) = _
  rw [← Fintype.prod_equiv (selectedTaggedEquiv false d).symm g f hE]
  simp only [TaggedRows,Fintype.prod_sum_type,Fintype.prod_sigma,g]
  simp_rw [ordinaryBoundedNativeProduct,graphIndexProduct,boundIndexProduct]
  have hj : (∏ j : HigherOrder d, boundedWidthProduct (ordinaryRows (d-2*j.val)) w H) =
      ∏ j ∈ Finset.Icc 3 (d/2), boundedWidthProduct (ordinaryRows (d-2*j)) w H :=
    (Finset.prod_subtype (Finset.Icc 3 (d/2)) (fun _ => Iff.rfl)
      (fun j => boundedWidthProduct (ordinaryRows (d-2*j)) w H)).symm
  change (∏ a ∈ ordinaryRows d, top a) *
    (boundedWidthProduct (ordinaryRows (d-3)) w H *
      (curvatureWidthProduct d w H *
        ∏ j : HigherOrder d, boundedWidthProduct (ordinaryRows (d-2*j.val)) w H)) = _
  rw [hj]
  ac_rfl

theorem baseWideRowWidth_product {k : ℕ} (hk : 6≤k) (w H : ℝ) :
    (∏ a : MonomialIndex k, baseWideRowWidth k hk w H a) =
      scalarWidthProduct k 2 w H * curvatureWidthProduct k w H := by
  classical
  let g : ℕ×ℕ → ℝ := fun p => if p=(0,0) then 1 else parentNativeWidth w H p.1 p.2
  let f : SelectedRow false k → ℝ := fun a =>
    if a.val.1=0 then g a.val.2 else liftedSelectedRowWidth w H a.val
  have hf0 : f (constantRow false k)=1 := rfl
  have hf (a : SelectedRow false k) (ha : a ≠ constantRow false k) :
      baseSelectedRowWidth w H a.val = f a := by
    by_cases h : a.val.1=0
    · have hj : a.val.2≠(0,0) := by
        intro hz
        exact ha (Subtype.ext (Prod.ext h hz))
      simp only [f,g,baseSelectedRowWidth,if_pos h,if_neg hj]
    · simp [f,baseSelectedRowWidth,liftedSelectedRowWidth,h]
  have hRet :
      (∏ a : RetainedRows false k, baseSelectedRowWidth w H a.val.val) = ∏ a, f a := by
    rw [← Finset.prod_subtype (Finset.univ.erase (constantRow false k))
      (fun a => by simp) (fun a => baseSelectedRowWidth w H a.val)]
    calc
      _ = ∏ a ∈ Finset.univ.erase (constantRow false k), f a := by
        apply Finset.prod_congr rfl
        intro a ha
        exact hf a (Finset.ne_of_mem_erase ha)
      _ = _ := Finset.prod_erase _ hf0
  have hTop : (∏ p ∈ ordinaryRows k, g p) = parentWidthProduct k 2 w H := by
    rw [← Finset.prod_erase (ordinaryRows k) (f:=g) (a:=(0,0)) (by simp [g])]
    unfold parentWidthProduct parentRows
    rw [if_pos rfl]
    apply Finset.prod_congr rfl
    intro a ha
    simp only [g,if_neg (Finset.ne_of_mem_erase ha),parentNativeWidth]
  have hE := Fintype.prod_equiv (baseWideRows k hk) (baseWideRowWidth k hk w H)
    (fun a => baseSelectedRowWidth w H a.val.val) (fun _ => rfl)
  rw [hE,hRet]
  change (∏ a : SelectedRow false k,
    if a.val.1=0 then g a.val.2 else liftedSelectedRowWidth w H a.val) = _
  rw [selectedRowWidthProduct,hTop]
  unfold scalarWidthProduct
  have hD : derivativeDegree k 2 = k := by unfold derivativeDegree; omega
  rw [hD]
  dsimp only
  have hEmpty : Finset.Icc (k+1) (k-1) = ∅ := Finset.Icc_eq_empty (by omega)
  simp only [if_true,hEmpty,Finset.prod_empty,mul_one]
  ac_rfl

private def triangleIndexEquiv (d : ℕ) : DegreeBoundedIndex 2 d ≃ ↥(triangularRows d) where
  toFun a := ⟨(a.val 0,a.val 1),mem_triangularRows.mpr (by
    simpa only [Fin.sum_univ_two] using a.property)⟩
  invFun a := ⟨![a.val.1,a.val.2],by
    simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using
      mem_triangularRows.mp a.property⟩
  left_inv a := by
    apply Subtype.ext
    ext i
    fin_cases i <;> rfl
  right_inv _ := rfl

private theorem parentRows_lifted {k r : ℕ} (hr : 1≤r) :
    parentRows k (r+2) = (triangularRows k).erase (0,0) := by
  rw [parentRows,if_neg (by omega)]

private def zeroLowerIndexEquiv (k r : ℕ) (hr : 1≤r) :
    layer k r 0 ≃ ↥(parentRows k (r+2)) where
  toFun a := ⟨(a.val.val 1,a.val.val 2),by
    have h := a.val.property.2
    unfold DifferentiationCoefficientChange.degree at h
    rw [Fin.sum_univ_three,a.property,zero_add] at h
    rw [parentRows_lifted hr,Finset.mem_erase]
    refine ⟨?_,mem_triangularRows.mpr h.2⟩
    intro he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    simp only at h1 h2
    omega⟩
  invFun a := by
    have h' : a.val ∈ (triangularRows k).erase (0,0) := by
      simpa only [parentRows_lifted hr] using a.property
    have h := Finset.mem_erase.mp h'
    have hsum := mem_triangularRows.mp h.2
    have hpos : 0<a.val.1+a.val.2 := by
      by_contra hle
      apply h.1
      exact Prod.ext (by omega) (by omega)
    exact ⟨⟨![0,a.val.1,a.val.2],by
      simpa [DifferentiationCoefficientChange.degree,Fin.sum_univ_three] using ⟨hr,hpos,hsum⟩⟩,rfl⟩
  left_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    ext i
    fin_cases i
    · exact a.property.symm
    · rfl
    · rfl
  right_inv _ := rfl

private theorem lower_zero_product {k r : ℕ} (hr : 1≤r) (w H : ℝ) :
    (∏ a : layer k r 0, lowerNativeRowWidth w H a.val) = parentWidthProduct k (r+2) w H := by
  classical
  rw [Fintype.prod_equiv (zeroLowerIndexEquiv k r hr) _
    (fun a => parentNativeWidth w H a.val.1 a.val.2)]
  · exact (Finset.prod_subtype (parentRows k (r+2)) (fun _ => Iff.rfl)
      (fun a => parentNativeWidth w H a.1 a.2)).symm
  · intro a
    simp [lowerNativeRowWidth,a.property,zeroLowerIndexEquiv]

private theorem lower_positive_product {k r j : ℕ} (hrk : r≤k) (hj : 0<j) (hjr : j<r) (w H : ℝ) :
    (∏ a : layer k r j, lowerNativeRowWidth w H a.val) = boundedWidthProduct (triangularRows (k-j)) w H := by
  classical
  let e := (positiveLayerNaturalEquiv k r j hj hjr hrk).trans (triangleIndexEquiv (k-j))
  rw [Fintype.prod_equiv e _ (fun a => boundedNativeWidth w H a.val.1 a.val.2)]
  · exact (Finset.prod_subtype (triangularRows (k-j)) (fun _ => Iff.rfl)
      (fun a => boundedNativeWidth w H a.1 a.2)).symm
  · intro a
    simp [lowerNativeRowWidth,a.property,hj.ne',e,triangleIndexEquiv,positiveLayerNaturalEquiv]
    rfl

private theorem nativeLower_product {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (w H : ℝ) :
    (∏ a : HIndex k r, lowerNativeRowWidth w H a) =
      parentWidthProduct k (r+2) w H *
        (∏ d ∈ Finset.Icc (k-r+1) (k-1), boundedWidthProduct (triangularRows d) w H) := by
  classical
  rw [← Fintype.prod_fiberwise (normalTag (k:=k) (r:=r)) (lowerNativeRowWidth w H)]
  have hLayer (j : Fin r) :
      (∏ a : {a : HIndex k r // normalTag a = j}, lowerNativeRowWidth w H a.val) =
        ∏ a : layer k r j.val, lowerNativeRowWidth w H a.val :=
    Fintype.prod_equiv (tagLayerEquiv k r j) _ _ (fun _ => rfl)
  simp_rw [hLayer]
  let j₀ : Fin r := ⟨0,by omega⟩
  rw [← Finset.mul_prod_erase Finset.univ
    (fun j : Fin r => ∏ a : layer k r j.val, lowerNativeRowWidth w H a.val)
    (Finset.mem_univ j₀)]
  have h₀ : (∏ a : layer k r j₀.val, lowerNativeRowWidth w H a.val) = parentWidthProduct k (r+2) w H :=
    lower_zero_product hr w H
  rw [h₀]
  congr 1
  refine Finset.prod_bij (fun j _ => k-j.val) ?_ ?_ ?_ ?_
  · intro j hj
    have hne := Finset.ne_of_mem_erase hj
    have hpos : 0<j.val := Nat.pos_of_ne_zero (fun hh => hne (Fin.ext hh))
    have hlt := j.isLt
    apply Finset.mem_Icc.mpr
    change k-r+1≤k-j.val ∧ k-j.val≤k-1
    omega
  · intro a _ b _ h
    apply Fin.ext
    have ha := a.isLt
    have hb := b.isLt
    change k-a.val=k-b.val at h
    omega
  · intro d hd
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hd
    let j : Fin r := ⟨k-d,by omega⟩
    have hne : j≠j₀ := by
      intro hj
      have e := congrArg Fin.val hj
      change k-d=0 at e
      omega
    refine ⟨j,Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩,?_⟩
    change k-(k-d)=d
    omega
  · intro j hj
    have hne := Finset.ne_of_mem_erase hj
    have hpos : 0<j.val := Nat.pos_of_ne_zero (fun hh => hne (Fin.ext hh))
    exact lower_positive_product hrk hpos j.isLt w H

theorem liftedWideRowWidth_product {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r) (w H : ℝ) :
    (∏ a : MonomialIndex k, liftedWideRowWidth k r hr hrk hD w H a) =
      scalarWidthProduct k (r+2) w H * curvatureWidthProduct (k-r) w H := by
  classical
  let D := k-r
  have hE := Fintype.prod_equiv (liftedWideRows k r hr hrk hD)
    (liftedWideRowWidth k r hr hrk hD w H)
    (Sum.elim (fun row => liftedSelectedRowWidth w H row.val) (lowerNativeRowWidth w H))
    (fun _ => rfl)
  rw [hE]
  simp only [Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,nativeLower_product hr hrk]
  have hFull : (∏ a : SelectedRow false D, liftedSelectedRowWidth w H a.val) =
      ∏ a : SelectedRow false D, (if a.val.1=0 then boundedNativeWidth w H a.val.2.1 a.val.2.2
        else liftedSelectedRowWidth w H a.val) := by
    apply Finset.prod_congr rfl
    intro a _
    by_cases h : a.val.1=0
    · simp [liftedSelectedRowWidth,h]
    · simp [h]
  rw [hFull,selectedRowWidthProduct D w H (fun a => boundedNativeWidth w H a.1 a.2)]
  change boundedWidthProduct (ordinaryRows D) w H *
    boundedWidthProduct (ordinaryRows (D-3)) w H * curvatureWidthProduct D w H *
    (∏ j ∈ Finset.Icc 3 (D/2), boundedWidthProduct (ordinaryRows (D-2*j)) w H) *
    (parentWidthProduct k (r+2) w H *
      ∏ d ∈ Finset.Icc (D+1) (k-1), boundedWidthProduct (triangularRows d) w H) = _
  unfold scalarWidthProduct
  have hEq : derivativeDegree k (r+2)=D := by unfold derivativeDegree D; omega
  rw [hEq]
  dsimp only
  rw [if_neg (by omega : r+2≠2)]
  ac_rfl

end
end PaperI.WideRibbon
