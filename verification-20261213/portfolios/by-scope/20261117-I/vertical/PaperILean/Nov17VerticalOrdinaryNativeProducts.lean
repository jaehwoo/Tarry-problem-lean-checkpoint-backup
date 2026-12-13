import PaperILean.Nov17VerticalOrdinaryScalarProduct
import PaperILean.OriginalWideNativeRowProduct

/-! Specialize the saved ordinary output row decomposition to the
literal long-first widths of I2576--2581. -/

noncomputable section
namespace PaperI.VerticalRibbon

open StrongAtlas StrongAtlasFixedInjectivity StrongAtlasFixedQuotientInterfaces
open StrongAtlasFixedQuotient (constantRow)
open StrongAtlasOutputCount DerivativeAtlasLayerIndex WideRibbon
open scoped BigOperators

def ordinaryVerticalGraphFactor (D : ℕ) (L W : ℝ) : ℝ :=
  L^(-SurfaceExponentMargins.x D)*W^(-SurfaceExponentMargins.x D+2*SurfaceExponentMargins.e D)

private def baseOrdinarySelectedWidth (D : ℕ) (L W e : ℝ) (a : ℕ × ℕ × ℕ) : ℝ :=
  if a.1=0 then parentVerticalWidth L W a.2.1 a.2.2
  else if a.1=1 then graphVerticalWidth false D L W e a.2.1 a.2.2
  else boundedVerticalWidth L W a.2.1 a.2.2

private def liftedOrdinarySelectedWidth (D : ℕ) (L W e : ℝ) (a : ℕ × ℕ × ℕ) : ℝ :=
  if a.1=1 then graphVerticalWidth false D L W e a.2.1 a.2.2
  else boundedVerticalWidth L W a.2.1 a.2.2

private def ordinaryLowerSelectedWidth {k r : ℕ} (L W : ℝ) (a : HIndex k r) : ℝ :=
  if a.val 0=0 then parentVerticalWidth L W (a.val 1) (a.val 2)
  else boundedVerticalWidth L W (a.val 1) (a.val 2)

local instance ordinaryNativeBoundFintype (d : ℕ) : Fintype (BoundIndex false d) :=
  Fintype.ofEquiv _ (ordinaryIndexEquiv d).symm

local instance ordinaryNativeGraphFintype (d : ℕ) : Fintype (GraphIndex false d) :=
  Fintype.ofEquiv _ (ordinaryGraphEquiv d).symm

local instance ordinaryNativeTaggedFintype (d : ℕ) : Fintype (TaggedRows false d) := by
  unfold TaggedRows
  infer_instance

private theorem boundIndexProduct (d : ℕ) (f : ℕ×ℕ → ℝ) :
    (∏ a : BoundIndex false d, f a.val) = ∏ a ∈ ordinaryRows d, f a :=
  (Finset.prod_subtype _ (fun a => ordinary_rows_match_atlas (d:=d) (i:=a.1) (j:=a.2)) f).symm

private theorem ordinaryBoundedNativeProduct (d : ℕ) (L W : ℝ) :
    (∏ a : BoundIndex false d, boundedVerticalWidth L W a.val.1 a.val.2) =
      boundedWidthProduct (ordinaryRows d) L W :=
  boundIndexProduct d (fun a => boundedVerticalWidth L W a.1 a.2)

private theorem selectedRowWidthProduct (D : ℕ) (hD : 6≤D) {L W : ℝ} (hL : 0<L) (hW : 0<W) (e : ℝ) (top : ℕ×ℕ → ℝ) :
    (∏ a : SelectedRow false D,
      if a.val.1=0 then top a.val.2 else liftedOrdinarySelectedWidth D L W e a.val) =
      (∏ a ∈ ordinaryRows D, top a) * boundedWidthProduct (ordinaryRows (D-3)) L W *
        ordinaryVerticalGraphFactor D L W *
        (∏ j ∈ Finset.Icc 3 (D/2), boundedWidthProduct (ordinaryRows (D-2*j)) L W) := by
  let f : SelectedRow false D → ℝ := fun a =>
    if a.val.1=0 then top a.val.2 else liftedOrdinarySelectedWidth D L W e a.val
  let g : TaggedRows false D → ℝ
    | .inl a => top a.val
    | .inr (.inl a) => boundedVerticalWidth L W a.val.1 a.val.2
    | .inr (.inr (.inl a)) => graphVerticalWidth false D L W e a.val.1 a.val.2
    | .inr (.inr (.inr a)) => boundedVerticalWidth L W a.2.val.1 a.2.val.2
  have hE : ∀ a, g a = f ((selectedTaggedEquiv false D).symm a) := by
    intro a
    change g a = f (taggedToSelected false D a)
    rcases a with a | (a | (a | ⟨j,a⟩))
    · simp [g,f,taggedToSelected]
    · simp [g,f,taggedToSelected,liftedOrdinarySelectedWidth]
    · simp [g,f,taggedToSelected,liftedOrdinarySelectedWidth]
    · have hj := (Finset.mem_Icc.mp j.property).1
      simp [g,f,taggedToSelected,liftedOrdinarySelectedWidth,show j.val≠0 by omega,show j.val≠1 by omega]
  change (∏ a, f a) = _
  rw [← Fintype.prod_equiv (selectedTaggedEquiv false D).symm g f hE]
  simp only [TaggedRows,Fintype.prod_sum_type,Fintype.prod_sigma,g]
  simp_rw [ordinaryBoundedNativeProduct,ordinaryGraphWidthProduct_exact hD hL hW e,boundIndexProduct]
  have hj : (∏ j : HigherOrder D, boundedWidthProduct (ordinaryRows (D-2*j.val)) L W) =
      ∏ j ∈ Finset.Icc 3 (D/2), boundedWidthProduct (ordinaryRows (D-2*j)) L W :=
    (Finset.prod_subtype (Finset.Icc 3 (D/2)) (fun _ => Iff.rfl)
      (fun j => boundedWidthProduct (ordinaryRows (D-2*j)) L W)).symm
  change (∏ a ∈ ordinaryRows D, top a) *
    (boundedWidthProduct (ordinaryRows (D-3)) L W *
      (ordinaryVerticalGraphFactor D L W *
        ∏ j : HigherOrder D, boundedWidthProduct (ordinaryRows (D-2*j.val)) L W)) = _
  rw [hj]
  unfold ordinaryVerticalGraphFactor
  ac_rfl

theorem baseVerticalRowWidth_factors {k : ℕ} (hk : 6≤k) {L W : ℝ} (hL : 0<L) (hW : 0<W) (e : ℝ) :
    (∏ a : MonomialIndex k, baseVerticalRowWidth false k hk L W e a) =
      ordinaryVerticalScalarProduct k 2 L W * ordinaryVerticalGraphFactor k L W := by
  classical
  let g : ℕ×ℕ → ℝ := fun p => if p=(0,0) then 1 else parentVerticalWidth L W p.1 p.2
  let f : SelectedRow false k → ℝ := fun a =>
    if a.val.1=0 then g a.val.2 else liftedOrdinarySelectedWidth k L W e a.val
  have hf0 : f (constantRow false k)=1 := rfl
  have hf (a : SelectedRow false k) (ha : a ≠ constantRow false k) :
      baseOrdinarySelectedWidth k L W e a.val = f a := by
    by_cases h : a.val.1=0
    · have hj : a.val.2≠(0,0) := by
        intro hz
        exact ha (Subtype.ext (Prod.ext h hz))
      simp only [f,g,baseOrdinarySelectedWidth,if_pos h,if_neg hj]
    · simp [f,baseOrdinarySelectedWidth,liftedOrdinarySelectedWidth,h]
  have hRet :
      (∏ a : RetainedRows false k, baseOrdinarySelectedWidth k L W e a.val.val) = ∏ a, f a := by
    rw [← Finset.prod_subtype (Finset.univ.erase (constantRow false k))
      (fun a => by simp) (fun a => baseOrdinarySelectedWidth k L W e a.val)]
    calc
      _ = ∏ a ∈ Finset.univ.erase (constantRow false k), f a := by
        apply Finset.prod_congr rfl
        intro a ha
        exact hf a (Finset.ne_of_mem_erase ha)
      _ = _ := Finset.prod_erase _ hf0
  have hTop : (∏ p ∈ ordinaryRows k, g p) = ordinaryVerticalParentProduct k 2 L W := by
    rw [← Finset.prod_erase (ordinaryRows k) (f:=g) (a:=(0,0)) (by simp [g])]
    unfold ordinaryVerticalParentProduct parentRows
    rw [if_pos rfl]
    apply Finset.prod_congr rfl
    intro a ha
    simp only [g,if_neg (Finset.ne_of_mem_erase ha)]
  have hE := Fintype.prod_equiv (baseVerticalRows false k hk) (baseVerticalRowWidth false k hk L W e)
    (fun a => baseOrdinarySelectedWidth k L W e a.val.val) (fun _ => rfl)
  rw [hE,hRet]
  change (∏ a : SelectedRow false k,
    if a.val.1=0 then g a.val.2 else liftedOrdinarySelectedWidth k L W e a.val) = _
  rw [selectedRowWidthProduct k hk hL hW e,hTop]
  unfold ordinaryVerticalScalarProduct
  have hD : derivativeDegree k 2 = k := by unfold derivativeDegree; omega
  rw [hD]
  dsimp only
  have hEmpty : Finset.Icc (k+1) (k-1) = ∅ := Finset.Icc_eq_empty (by omega)
  simp only [if_true,hEmpty,Finset.prod_empty,mul_one]
  ac_rfl

open private PaperI.WideRibbon.zeroLowerIndexEquiv from PaperILean.OriginalWideNativeRowProduct in
private theorem lower_zero_product {k r : ℕ} (hr : 1≤r) (L W : ℝ) :
    (∏ a : layer k r 0, ordinaryLowerSelectedWidth L W a.val) = ordinaryVerticalParentProduct k (r+2) L W := by
  classical
  rw [Fintype.prod_equiv (PaperI.WideRibbon.zeroLowerIndexEquiv k r hr) _
    (fun a => parentVerticalWidth L W a.val.1 a.val.2)]
  · exact (Finset.prod_subtype (parentRows k (r+2)) (fun _ => Iff.rfl)
      (fun a => parentVerticalWidth L W a.1 a.2)).symm
  · intro a
    simp [ordinaryLowerSelectedWidth,a.property,PaperI.WideRibbon.zeroLowerIndexEquiv]

open private PaperI.WideRibbon.triangleIndexEquiv from PaperILean.OriginalWideNativeRowProduct in
private theorem lower_positive_product {k r j : ℕ} (hrk : r≤k) (hj : 0<j) (hjr : j<r) (L W : ℝ) :
    (∏ a : layer k r j, ordinaryLowerSelectedWidth L W a.val) = boundedWidthProduct (triangularRows (k-j)) L W := by
  classical
  let e := (positiveLayerNaturalEquiv k r j hj hjr hrk).trans (PaperI.WideRibbon.triangleIndexEquiv (k-j))
  rw [Fintype.prod_equiv e _ (fun a => boundedVerticalWidth L W a.val.1 a.val.2)]
  · exact (Finset.prod_subtype (triangularRows (k-j)) (fun _ => Iff.rfl)
      (fun a => boundedVerticalWidth L W a.1 a.2)).symm
  · intro a
    simp [ordinaryLowerSelectedWidth,a.property,hj.ne',e,PaperI.WideRibbon.triangleIndexEquiv,positiveLayerNaturalEquiv]
    rfl

private theorem nativeLower_product {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (L W : ℝ) :
    (∏ a : HIndex k r, ordinaryLowerSelectedWidth L W a) =
      ordinaryVerticalParentProduct k (r+2) L W *
        (∏ d ∈ Finset.Icc (k-r+1) (k-1), boundedWidthProduct (triangularRows d) L W) := by
  classical
  rw [← Fintype.prod_fiberwise (normalTag (k:=k) (r:=r)) (ordinaryLowerSelectedWidth L W)]
  have hLayer (j : Fin r) :
      (∏ a : {a : HIndex k r // normalTag a = j}, ordinaryLowerSelectedWidth L W a.val) =
        ∏ a : layer k r j.val, ordinaryLowerSelectedWidth L W a.val :=
    Fintype.prod_equiv (tagLayerEquiv k r j) _ _ (fun _ => rfl)
  simp_rw [hLayer]
  let j₀ : Fin r := ⟨0,by omega⟩
  rw [← Finset.mul_prod_erase Finset.univ
    (fun j : Fin r => ∏ a : layer k r j.val, ordinaryLowerSelectedWidth L W a.val)
    (Finset.mem_univ j₀)]
  have h₀ : (∏ a : layer k r j₀.val, ordinaryLowerSelectedWidth L W a.val) = ordinaryVerticalParentProduct k (r+2) L W :=
    lower_zero_product hr L W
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
    exact lower_positive_product hrk hpos j.isLt L W

theorem liftedVerticalRowWidth_factors {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r) {L W : ℝ} (hL : 0<L) (hW : 0<W) (e : ℝ) :
    (∏ a : MonomialIndex k, liftedVerticalRowWidth false k r hr hrk hD L W e a) =
      ordinaryVerticalScalarProduct k (r+2) L W * ordinaryVerticalGraphFactor (k-r) L W := by
  classical
  let D := k-r
  have hE := Fintype.prod_equiv (liftedVerticalRows false k r hr hrk hD)
    (liftedVerticalRowWidth false k r hr hrk hD L W e)
    (Sum.elim (fun row => liftedOrdinarySelectedWidth D L W e row.val) (ordinaryLowerSelectedWidth L W))
    (by
      intro a
      unfold liftedVerticalRowWidth
      cases liftedVerticalRows false k r hr hrk hD a <;> rfl)
  rw [hE]
  simp only [Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,nativeLower_product hr hrk]
  have hFull : (∏ a : SelectedRow false D, liftedOrdinarySelectedWidth D L W e a.val) =
      ∏ a : SelectedRow false D, (if a.val.1=0 then boundedVerticalWidth L W a.val.2.1 a.val.2.2
        else liftedOrdinarySelectedWidth D L W e a.val) := by
    apply Finset.prod_congr rfl
    intro a _
    by_cases h : a.val.1=0
    · simp [liftedOrdinarySelectedWidth,h]
    · simp [h]
  rw [hFull,selectedRowWidthProduct D hD hL hW e (fun a => boundedVerticalWidth L W a.1 a.2)]
  change boundedWidthProduct (ordinaryRows D) L W *
    boundedWidthProduct (ordinaryRows (D-3)) L W * ordinaryVerticalGraphFactor D L W *
    (∏ j ∈ Finset.Icc 3 (D/2), boundedWidthProduct (ordinaryRows (D-2*j)) L W) *
    (ordinaryVerticalParentProduct k (r+2) L W *
      ∏ d ∈ Finset.Icc (D+1) (k-1), boundedWidthProduct (triangularRows d) L W) = _
  unfold ordinaryVerticalScalarProduct
  have hEq : derivativeDegree k (r+2)=D := by unfold derivativeDegree D; omega
  rw [hEq]
  dsimp only
  rw [if_neg (by omega : r+2≠2)]
  ac_rfl


private theorem cast_surface_square_index_sum (d : ℕ) :
    (ScalarBlockAssembly.s d : ℝ) = squareIndexSum d := by
  have hdiv : 2 ∣ d*(d+1)^2 := by
    by_cases h : d%2=0
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _
    · have hd : 2 ∣ d+1 := Nat.dvd_of_mod_eq_zero (by omega)
      exact dvd_mul_of_dvd_right (dvd_pow hd (by decide : (2:ℕ) ≠ 0)) _
  unfold ScalarBlockAssembly.s squareIndexSum
  rw [Nat.cast_div_charZero hdiv]
  push_cast
  rfl

theorem scalarIndexSum_eq_surface_U {k m : ℕ} (hm : 2≤m) (hmk : m≤k) :
    scalarIndexSum k m = SurfaceExponentMargins.U k m := by
  let D := derivativeDegree k m
  have hD : D≤k := by unfold D derivativeDegree; omega
  have hchi : PaperI.chi D ≤ PaperI.chi k := Nat.choose_le_choose 4 (by omega)
  unfold scalarIndexSum SurfaceExponentMargins.U ScalarBlockAssembly.U
  change squareIndexSum D + squareIndexSum (D-3) +
    (∑ r ∈ Finset.Icc 3 (D/2), squareIndexSum (D-2*r)) + (PaperI.chi k : ℝ) - PaperI.chi D =
    ((ScalarBlockAssembly.h D + PaperI.chi k - PaperI.chi D : ℕ) : ℝ)
  rw [Nat.cast_sub (le_trans hchi (Nat.le_add_left _ _))]
  unfold ScalarBlockAssembly.h
  push_cast
  simp_rw [cast_surface_square_index_sum]

/-- Exact I2576 native coefficient widths in the ordinary two-dimensional phase. -/
theorem baseVerticalRowWidth_product_exact {k : ℕ} (hk : 6≤k) {L W : ℝ} (hL : 0<L) (hW : 0<W) (e : ℝ) :
    (∏ a : MonomialIndex k, baseVerticalRowWidth false k hk L W e a) =
      (L^(-SurfaceExponentMargins.U k 2+2*(k:ℝ)) *
       W^(-SurfaceExponentMargins.U k 2+SurfaceExponentMargins.c k 2)) *
       (L^(-SurfaceExponentMargins.x k) *
        W^(-SurfaceExponentMargins.x k+2*SurfaceExponentMargins.e k)) := by
  rw [baseVerticalRowWidth_factors hk hL hW e,
      ordinaryVerticalScalarProduct_exact (m:=2) (by omega) (by omega) hL hW,
      scalarIndexSum_eq_surface_U (by omega : 2≤(2:ℕ)) (by omega)]
  rfl

/-- Exact I2581 native coefficient widths in the ordinary lifted phase. -/
theorem liftedVerticalRowWidth_product_exact {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r)
    {L W : ℝ} (hL : 0<L) (hW : 0<W) (e : ℝ) :
    (∏ a : MonomialIndex k, liftedVerticalRowWidth false k r hr hrk hD L W e a) =
      (L^(-SurfaceExponentMargins.U k (r+2)+2*(k:ℝ)) *
       W^(-SurfaceExponentMargins.U k (r+2)+SurfaceExponentMargins.c k (r+2))) *
       (L^(-SurfaceExponentMargins.x (k-r)) *
        W^(-SurfaceExponentMargins.x (k-r)+2*SurfaceExponentMargins.e (k-r))) := by
  rw [liftedVerticalRowWidth_factors hr hrk hD hL hW e,
      ordinaryVerticalScalarProduct_exact (m:=r+2) (by omega) (by omega) hL hW,
      scalarIndexSum_eq_surface_U (by omega : 2≤r+2) (by omega)]
  rfl

end PaperI.VerticalRibbon
