import PaperILean.OriginalWideNativeRowProduct
import PaperILean.OriginalWideRibbonOutputBox

/-! Native scalar and graph widths for Paper I, lines 2641–2645 and 2663. -/
noncomputable section
namespace PaperI.CollarVolume
open WideRibbon StrongAtlas StrongAtlasFixedInjectivity StrongAtlasFixedQuotientInterfaces
open StrongAtlasFixedQuotient (constantRow)
open StrongAtlasOutputCount DerivativeAtlasLayerIndex
open MeasureTheory NullSlice
open scoped BigOperators ENNReal

def scalarWidth (L : ℝ) (i j : ℕ) := boundedNativeWidth 1 L j i
def parentWidth (L : ℝ) (i j : ℕ) := parentNativeWidth 1 L j i

def selectedWidth (parent : Bool) (L : ℝ) (a : ℕ × ℕ × ℕ) : ℝ :=
  if a.1=1 then 1 else if parent ∧ a.1=0 then parentWidth L a.2.1 a.2.2
  else scalarWidth L a.2.1 a.2.2

def lowerWidth {k r : ℕ} (L : ℝ) (a : HIndex k r) : ℝ :=
  if a.val 0=0 then parentWidth L (a.val 1) (a.val 2)
  else scalarWidth L (a.val 1) (a.val 2)

def baseCollarRowWidth (k : ℕ) (hk : 6≤k) (L : ℝ) (a : MonomialIndex k) : ℝ :=
  selectedWidth true L ((baseWideRows k hk) a).val.val

def liftedCollarRowWidth (k r : ℕ) (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r)
    (L : ℝ) (a : MonomialIndex k) : ℝ :=
  Sum.elim (fun row : SelectedRow false (k-r) => selectedWidth false L row.val) (lowerWidth L) ((liftedWideRows k r hr hrk hD) a)

local instance (d : ℕ) : Fintype (BoundIndex false d) := Fintype.ofEquiv _ (ordinaryIndexEquiv d).symm
local instance (d : ℕ) : Fintype (GraphIndex false d) := Fintype.ofEquiv _ (ordinaryGraphEquiv d).symm
local instance (d : ℕ) : Fintype (TaggedRows false d) := by unfold TaggedRows; infer_instance

private theorem swap_product (S : Finset (ℕ×ℕ)) (hs : ∀ p : ℕ×ℕ, p.swap ∈ S ↔ p ∈ S)
    (f : ℕ×ℕ → ℝ) : (∏ p ∈ S, f p.swap) = ∏ p ∈ S, f p := by
  have he : S.map (Equiv.prodComm ℕ ℕ).toEmbedding = S := by
    ext p
    constructor
    · intro h
      obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp h
      exact (hs q).2 hq
    · intro hp
      exact Finset.mem_map.mpr ⟨p.swap,(hs p).2 hp,Prod.swap_swap p⟩
  conv_rhs => rw [← he, Finset.prod_map]
  rfl

private theorem ordinary_swap (d : ℕ) (p : ℕ×ℕ) : p.swap ∈ ordinaryRows d ↔ p ∈ ordinaryRows d := by
  rcases p with ⟨i,j⟩
  simp [mem_ordinaryRows,and_comm]
private theorem triangle_swap (d : ℕ) (p : ℕ×ℕ) : p.swap ∈ triangularRows d ↔ p ∈ triangularRows d := by
  rcases p with ⟨i,j⟩
  simp [mem_triangularRows,add_comm]

private theorem parent_product (k m : ℕ) (L : ℝ) :
    (∏ p ∈ parentRows k m, parentWidth L p.1 p.2) = parentWidthProduct k m 1 L := by
  apply swap_product _ _ (fun p => parentNativeWidth 1 L p.1 p.2)
  rintro ⟨i,j⟩
  by_cases h : m=2 <;> simp [parentRows,h,mem_ordinaryRows,mem_triangularRows,add_comm,and_comm,or_comm]

private theorem scalar_product (S : Finset (ℕ×ℕ)) (h : ∀ p : ℕ×ℕ, p.swap∈S ↔ p∈S) (L : ℝ) :
    (∏ p ∈ S, scalarWidth L p.1 p.2) = boundedWidthProduct S 1 L :=
  swap_product _ h (fun p => boundedNativeWidth 1 L p.1 p.2)

open private PaperI.WideRibbon.boundIndexProduct from PaperILean.OriginalWideNativeRowProduct in
private theorem scalar_index_product (d : ℕ) (L : ℝ) :
    (∏ a : BoundIndex false d, scalarWidth L a.val.1 a.val.2) = boundedWidthProduct (ordinaryRows d) 1 L :=
  (PaperI.WideRibbon.boundIndexProduct d _).trans (scalar_product _ (ordinary_swap d) L)

open private PaperI.WideRibbon.boundIndexProduct from PaperILean.OriginalWideNativeRowProduct in
private theorem selected_product (d : ℕ) (L : ℝ) (top : ℕ×ℕ → ℝ) :
    (∏ a : SelectedRow false d, if a.val.1=0 then top a.val.2 else selectedWidth false L a.val) =
      (∏ a ∈ ordinaryRows d, top a) * boundedWidthProduct (ordinaryRows (d-3)) 1 L *
        (∏ j ∈ Finset.Icc 3 (d/2), boundedWidthProduct (ordinaryRows (d-2*j)) 1 L) := by
  let f : SelectedRow false d → ℝ := fun a => if a.val.1=0 then top a.val.2 else selectedWidth false L a.val
  let g : TaggedRows false d → ℝ
    | .inl a => top a.val
    | .inr (.inl a) => scalarWidth L a.val.1 a.val.2
    | .inr (.inr (.inl _)) => 1
    | .inr (.inr (.inr a)) => scalarWidth L a.2.val.1 a.2.val.2
  have hE : ∀ a, g a = f ((selectedTaggedEquiv false d).symm a) := by
    intro a
    change g a = f (taggedToSelected false d a)
    rcases a with a | (a | (a | ⟨j,a⟩))
    · simp [g,f,taggedToSelected]
    · simp [g,f,taggedToSelected,selectedWidth]
    · simp [g,f,taggedToSelected,selectedWidth]
    · have hj := (Finset.mem_Icc.mp j.property).1
      simp [g,f,taggedToSelected,selectedWidth,show j.val≠0 by omega,show j.val≠1 by omega]
  change (∏ a, f a) = _
  rw [← Fintype.prod_equiv (selectedTaggedEquiv false d).symm g f hE]
  simp only [TaggedRows,Fintype.prod_sum_type,Fintype.prod_sigma,g,Finset.prod_const_one,one_mul]
  simp_rw [scalar_index_product,PaperI.WideRibbon.boundIndexProduct]
  have hj : (∏ j : HigherOrder d, boundedWidthProduct (ordinaryRows (d-2*j.val)) 1 L) =
      ∏ j ∈ Finset.Icc 3 (d/2), boundedWidthProduct (ordinaryRows (d-2*j)) 1 L :=
    (Finset.prod_subtype (Finset.Icc 3 (d/2)) (fun _ => Iff.rfl)
      (fun j => boundedWidthProduct (ordinaryRows (d-2*j)) 1 L)).symm
  rw [hj]
  ring

theorem base_widths_product {k : ℕ} (hk : 6≤k) (L : ℝ) :
    (∏ a : MonomialIndex k, baseCollarRowWidth k hk L a) = scalarWidthProduct k 2 1 L := by
  classical
  let g : ℕ×ℕ → ℝ := fun p => if p=(0,0) then 1 else parentWidth L p.1 p.2
  let f : SelectedRow false k → ℝ := fun a =>
    if a.val.1=0 then g a.val.2 else selectedWidth false L a.val
  have hf0 : f (constantRow false k)=1 := rfl
  have hf (a : SelectedRow false k) (ha : a ≠ constantRow false k) :
      selectedWidth true L a.val = f a := by
    by_cases h : a.val.1=0
    · have hj : a.val.2≠(0,0) := fun hz => ha (Subtype.ext (Prod.ext h hz))
      simp only [f,g,if_pos h,if_neg hj,selectedWidth,h]
      simp
    · simp [f,selectedWidth,h]
  have hRet :
      (∏ a : RetainedRows false k, selectedWidth true L a.val.val) = ∏ a, f a := by
    rw [← Finset.prod_subtype (Finset.univ.erase (constantRow false k))
      (fun a => by simp) (fun a => selectedWidth true L a.val)]
    calc
      _ = ∏ a ∈ Finset.univ.erase (constantRow false k), f a := by
        apply Finset.prod_congr rfl
        intro a ha
        exact hf a (Finset.ne_of_mem_erase ha)
      _ = _ := Finset.prod_erase _ hf0
  have hTop : (∏ p ∈ ordinaryRows k, g p) = parentWidthProduct k 2 1 L := by
    rw [← Finset.prod_erase (ordinaryRows k) (f:=g) (a:=(0,0)) (by simp [g]),← parent_product]
    unfold parentRows
    rw [if_pos rfl]
    apply Finset.prod_congr rfl
    intro a ha
    simp only [g,if_neg (Finset.ne_of_mem_erase ha)]
  have hE := Fintype.prod_equiv (baseWideRows k hk) (baseCollarRowWidth k hk L)
    (fun a => selectedWidth true L a.val.val) (fun _ => rfl)
  rw [hE,hRet]
  change (∏ a : SelectedRow false k, if a.val.1=0 then g a.val.2 else selectedWidth false L a.val) = _
  rw [selected_product,hTop]
  unfold scalarWidthProduct
  have hD : derivativeDegree k 2 = k := by unfold derivativeDegree; omega
  rw [hD]
  dsimp only
  simp [Finset.Icc_eq_empty (by omega : ¬ k+1≤k-1)]

open private PaperI.WideRibbon.zeroLowerIndexEquiv from PaperILean.OriginalWideNativeRowProduct in
private theorem lower_zero {k r : ℕ} (hr : 1≤r) (L : ℝ) :
    (∏ a : layer k r 0, lowerWidth L a.val) = parentWidthProduct k (r+2) 1 L := by
  classical
  rw [← parent_product,Fintype.prod_equiv (PaperI.WideRibbon.zeroLowerIndexEquiv k r hr) _
    (fun a => parentWidth L a.val.1 a.val.2)]
  · exact (Finset.prod_subtype (parentRows k (r+2)) (fun _ => Iff.rfl) (fun a => parentWidth L a.1 a.2)).symm
  · intro a
    simp [lowerWidth,a.property,PaperI.WideRibbon.zeroLowerIndexEquiv]

open private PaperI.WideRibbon.triangleIndexEquiv from PaperILean.OriginalWideNativeRowProduct in
private theorem lower_pos {k r j : ℕ} (hrk : r≤k) (hj : 0<j) (hjr : j<r) (L : ℝ) :
    (∏ a : layer k r j, lowerWidth L a.val) = boundedWidthProduct (triangularRows (k-j)) 1 L := by
  classical
  let e := (positiveLayerNaturalEquiv k r j hj hjr hrk).trans (PaperI.WideRibbon.triangleIndexEquiv (k-j))
  rw [← scalar_product _ (triangle_swap _) L,Fintype.prod_equiv e _
    (fun a => scalarWidth L a.val.1 a.val.2)]
  · exact (Finset.prod_subtype (triangularRows (k-j)) (fun _ => Iff.rfl) (fun a => scalarWidth L a.1 a.2)).symm
  · intro a
    simp [lowerWidth,a.property,hj.ne',e,PaperI.WideRibbon.triangleIndexEquiv,positiveLayerNaturalEquiv]
    rfl
private theorem lower_product {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (L : ℝ) :
    (∏ a : HIndex k r, lowerWidth L a) =
      parentWidthProduct k (r+2) 1 L *
        (∏ d ∈ Finset.Icc (k-r+1) (k-1), boundedWidthProduct (triangularRows d) 1 L) := by
  classical
  rw [← Fintype.prod_fiberwise (normalTag (k:=k) (r:=r)) (lowerWidth L)]
  have hLayer (j : Fin r) :
      (∏ a : {a : HIndex k r // normalTag a = j}, lowerWidth L a.val) =
        ∏ a : layer k r j.val, lowerWidth L a.val :=
    Fintype.prod_equiv (tagLayerEquiv k r j) _ _ (fun _ => rfl)
  simp_rw [hLayer]
  let j₀ : Fin r := ⟨0,by omega⟩
  rw [← Finset.mul_prod_erase Finset.univ
    (fun j : Fin r => ∏ a : layer k r j.val, lowerWidth L a.val)
    (Finset.mem_univ j₀)]
  have h₀ : (∏ a : layer k r j₀.val, lowerWidth L a.val) = parentWidthProduct k (r+2) 1 L :=
    lower_zero hr L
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
    exact lower_pos hrk hpos j.isLt L

theorem lifted_widths_product {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r) (L : ℝ) :
    (∏ a : MonomialIndex k, liftedCollarRowWidth k r hr hrk hD L a) =
      scalarWidthProduct k (r+2) 1 L := by
  classical
  let D := k-r
  have hE := Fintype.prod_equiv (liftedWideRows k r hr hrk hD)
    (liftedCollarRowWidth k r hr hrk hD L)
    (Sum.elim (fun row => selectedWidth false L row.val) (lowerWidth L)) (fun _ => rfl)
  rw [hE]
  simp only [Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,lower_product hr hrk]
  have hFull : (∏ a : SelectedRow false D, selectedWidth false L a.val) =
      ∏ a : SelectedRow false D, (if a.val.1=0 then scalarWidth L a.val.2.1 a.val.2.2
        else selectedWidth false L a.val) := by
    apply Finset.prod_congr rfl
    intro a _
    by_cases h : a.val.1=0 <;> simp [selectedWidth,h]
  rw [hFull,selected_product D L (fun a => scalarWidth L a.1 a.2),scalar_product _ (ordinary_swap D)]
  unfold scalarWidthProduct
  have hEq : derivativeDegree k (r+2)=D := by unfold derivativeDegree D; omega
  rw [hEq]
  dsimp only
  rw [if_neg (by omega : r+2≠2)]
  ring

theorem native_scalar_power {k m : ℕ} (hm : 2≤m) (hmk : m≤k) {L : ℝ} (hL : 0<L) :
    scalarWidthProduct k m 1 L = L^(-scalarIndexSum k m+k) := by
  simpa using scalar_width_product_exact hm hmk (show (0:ℝ)<1 by norm_num) hL

private theorem scalarWidth_nonneg {L : ℝ} (hL : 0≤L) (i j : ℕ) : 0≤scalarWidth L i j := by
  unfold scalarWidth boundedNativeWidth
  positivity

private theorem parentWidth_nonneg {L : ℝ} (hL : 0≤L) (i j : ℕ) : 0≤parentWidth L i j := by
  unfold parentWidth parentNativeWidth
  positivity

private theorem selected_nonneg {L : ℝ} (hL : 0≤L) (p : Bool) (a : ℕ × ℕ × ℕ) :
    0≤selectedWidth p L a := by
  unfold selectedWidth
  split
  · norm_num
  split
  · exact parentWidth_nonneg hL _ _
  · exact scalarWidth_nonneg hL _ _

theorem base_width_nonneg {k : ℕ} (hk : 6≤k) {L : ℝ} (hL : 0≤L) (i : MonomialIndex k) :
    0≤baseCollarRowWidth k hk L i := selected_nonneg hL _ _

theorem lifted_width_nonneg {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r) {L : ℝ}
    (hL : 0≤L) (i : MonomialIndex k) : 0≤liftedCollarRowWidth k r hr hrk hD L i := by
  unfold liftedCollarRowWidth
  cases liftedWideRows k r hr hrk hD i with
  | inl a => exact selected_nonneg hL _ _
  | inr a =>
    change 0≤lowerWidth L a
    unfold lowerWidth
    split
    · exact parentWidth_nonneg hL _ _
    · exact scalarWidth_nonneg hL _ _

theorem base_width_graph {k : ℕ} (hk : 6≤k) (L : ℝ) (a : GraphRows false k) :
    baseCollarRowWidth k hk L (baseWideGraphSlots k hk a) = 1 := by
  change selectedWidth true L (((baseWideRows k hk) ((baseWideRows k hk).symm _)).val.val) = _
  rw [Equiv.apply_symm_apply]
  change selectedWidth true L a.val.val = _
  simp [selectedWidth,a.property]

theorem lifted_width_graph {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r)
    (L : ℝ) (a : GraphRows false (k-r)) :
    liftedCollarRowWidth k r hr hrk hD L (liftedWideGraphSlots k r hr hrk hD a) = 1 := by
  have he : liftedWideGraphSlots k r hr hrk hD a =
      (liftedWideRows k r hr hrk hD).symm (.inl a.val) := by
    unfold liftedWideGraphSlots liftedWideRows
    simp [Equiv.symm_trans_apply,Equiv.sumCongr_symm,Equiv.sumCongr_apply]
  rw [he,liftedCollarRowWidth,Equiv.apply_symm_apply]
  simp [selectedWidth,a.property]

open OrderMSlice OrderMIncidence
theorem base_box_volume {k : ℕ} (hk : 6≤k) (r : Fin 4 ↪ MonomialIndex k)
    (s : Fin 4 ↪ GraphRows false k) {L A : ℝ} (hL : 0<L) (hA : 0≤A) :
    let j := s.trans (baseWideGraphSlots k hk)
    let b := baseCollarRowWidth k hk L
    let box := symmetricOutputBox (fun i : FreeIndex r => A*b (freePlacement r j i).val)
    MeasurableSet box ∧ volume box = ENNReal.ofReal ((2*A)^(Fintype.card (FreeIndex r)) *
      L^(-scalarIndexSum k 2+k)) := by
  dsimp only
  have hb := actual_wide_output_box_volume r (s.trans (baseWideGraphSlots k hk)) A hA
    _ (base_width_nonneg hk hL.le) (fun i => base_width_graph hk L (s i))
  rwa [base_widths_product,native_scalar_power (by decide) (by omega) hL] at hb

theorem lifted_box_volume {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r)
    (p : Fin 4 ↪ MonomialIndex k) (s : Fin 4 ↪ GraphRows false (k-r)) {L A : ℝ}
    (hL : 0<L) (hA : 0≤A) :
    let j := s.trans (liftedWideGraphSlots k r hr hrk hD)
    let b := liftedCollarRowWidth k r hr hrk hD L
    let box := symmetricOutputBox (fun i : FreeIndex p => A*b (freePlacement p j i).val)
    MeasurableSet box ∧ volume box = ENNReal.ofReal ((2*A)^(Fintype.card (FreeIndex p)) *
      L^(-scalarIndexSum k (r+2)+k)) := by
  dsimp only
  have hb := actual_wide_output_box_volume p (s.trans (liftedWideGraphSlots k r hr hrk hD)) A hA
    _ (lifted_width_nonneg hr hrk hD hL.le) (fun i => lifted_width_graph hr hrk hD L (s i))
  rwa [lifted_widths_product,native_scalar_power (by omega) (by omega) hL] at hb

end PaperI.CollarVolume
