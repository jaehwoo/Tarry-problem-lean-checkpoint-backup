import PaperILean.GaussAtlasSliceActual
import PaperILean.GaussRawIndices
import PaperILean.OriginalWideRibbonOutputBox

noncomputable section

namespace PaperI.GaussVolume

open GaussAtlas NormalFiltrationComplete GaussRawIndices
open Set MeasureTheory
open scoped BigOperators ENNReal

private def rowCoordinates {k : ℕ} (w : Bool) (a : Rows k) : RawIndex :=
  ⟨a.1.val,rowPair w a⟩

private theorem rowCoordinates_injective (k : ℕ) (w : Bool) :
    Function.Injective (rowCoordinates (k:=k) w) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ he
  have hb : a=b := Fin.ext (congrArg (fun q : RawIndex => q.1) he)
  subst b
  have hp : rowPair w ⟨a,x⟩=rowPair w ⟨a,y⟩ :=
    congrArg (fun q : RawIndex => q.2) he
  cases w
  · exact congrArg (Sigma.mk a) (Prod.ext (Fin.ext (congrArg Prod.fst hp))
      (Fin.ext (congrArg Prod.snd hp)))
  · apply (weightedRowEquiv k).injective
    change (⟨a,WeightedQuadraticRestriction.weightedIndexEquiv _ x⟩ : WeightedNormalRows k) =
      ⟨a,WeightedQuadraticRestriction.weightedIndexEquiv _ y⟩
    exact congrArg (Sigma.mk a) (Subtype.ext hp)

private theorem rowCoordinates_has_row {k : ℕ} (w : Bool) (p : RawIndex)
    (hord : p.1 ≤ k/2)
    (haxis : if w then p.2.1+2*p.2.2 ≤ 2*(k-2*p.1) else
      p.2.1 ≤ k-2*p.1 ∧ p.2.2 ≤ k-2*p.1) :
    ∃ a : Rows k, rowCoordinates w a=p := by
  let n : Orders k := ⟨p.1,by omega⟩
  cases w
  · exact ⟨⟨n,⟨⟨p.2.1,Nat.lt_succ_of_le haxis.1⟩,
      ⟨p.2.2,Nat.lt_succ_of_le haxis.2⟩⟩⟩,rfl⟩
  · let b : WeightedNormalRows k := ⟨n,⟨p.2,haxis⟩⟩
    refine ⟨(weightedRowEquiv k).symm b,?_⟩
    change (⟨p.1,((weightedRowEquiv k) ((weightedRowEquiv k).symm b)).2.val⟩ : RawIndex)=p
    rw [Equiv.apply_symm_apply]

private theorem rowCoordinates_constant (k : ℕ) (w : Bool) :
    rowCoordinates w (constantRow k w) = ⟨0,(0,0)⟩ := by
  simp only [rowCoordinates,constantRow_order,constantRow_pair]
  rfl

/-- The scalar rows of the actual retained atlas are precisely the rows in
the accepted raw-index theorem. The only excluded scalar is the parent constant. -/
private def gaussScalarRowsEquiv {k m : ℕ} (hk : 6≤k) (hm : 2≤m) (hmk : 2*m≤k) (w : Bool) :
    {a : RetainedRows k w // a.val.1.val≠m-1} ≃ {p // p∈rawRows w k m} := by
  let hmem := (gauss_raw_index_amplitude_stage k m hk hm hmk).1 w
  let into : {a : RetainedRows k w // a.val.1.val≠m-1} → {p // p∈rawRows w k m} :=
    fun a => ⟨rowCoordinates w a.val.val, (hmem _).mpr
      ⟨by have h := a.val.val.1.isLt; exact Nat.le_of_lt_succ h,
        a.property,rowPair_bounds w a.val.val,by
          rintro ⟨h0,h1,h2⟩
          apply a.val.property
          apply rowCoordinates_injective k w
          rw [rowCoordinates_constant]
          change (⟨a.val.val.1.val,rowPair w a.val.val⟩ : RawIndex)=⟨0,(0,0)⟩
          change a.val.val.1.val=0 at h0
          rw [h0,show rowPair w a.val.val=(0,0) from Prod.ext h1 h2]⟩⟩
  refine Equiv.ofBijective into ⟨?_,?_⟩
  · intro a b he
    exact Subtype.ext (Subtype.ext (rowCoordinates_injective k w
      (congrArg (fun p : {p // p∈rawRows w k m} => p.val) he)))
  · rintro ⟨p,hp⟩
    obtain ⟨hord,hgraph,haxis,hconstant⟩ := (hmem p).mp hp
    obtain ⟨a,ha⟩ := rowCoordinates_has_row w p hord haxis
    have hOrd : a.1.val=p.1 := congrArg (fun q : RawIndex => q.1) ha
    have hConst : a≠constantRow k w := by
      intro he
      rw [he,rowCoordinates_constant] at ha
      have h0 := congrArg (fun q : RawIndex => q.1) ha.symm
      have h1 := congrArg (fun q : RawIndex => q.2.1) ha.symm
      have h2 := congrArg (fun q : RawIndex => q.2.2) ha.symm
      exact hconstant ⟨h0,h1,h2⟩
    exact ⟨⟨⟨a,hConst⟩,hOrd ▸ hgraph⟩,Subtype.ext ha⟩

abbrev GaussVolumeRows {k : ℕ} (n : Orders k) (hn : n.val≠0)
    (hg : 2≤k-2*n.val) (w : Bool) := EmbeddingComplement (physicalGaussOutputRows k n hn hg w)

private theorem physicalOutput_order {k : ℕ} (n : Orders k) (hn : n.val≠0)
    (hg : 2≤k-2*n.val) (w : Bool) (i : Fin 4) :
    (physicalGaussOutputRows k n hn hg w i).val.1 = n :=
  quadraticGraphRowEmbedding_order k n hn hg w _

private def actualScalarRowsEquiv {k m : ℕ}
    (hk : 6≤k) (hm : 2≤m) (hmk : 2*m≤k)
    (n : Orders k) (hnm : n.val=m-1) (hn : n.val≠0)
    (hg : 2≤k-2*n.val) (w : Bool) :
    {i : GaussVolumeRows n hn hg w // i.val.val.1.val≠m-1} ≃ {p // p∈rawRows w k m} := by
  let e : {i : GaussVolumeRows n hn hg w // i.val.val.1.val≠m-1} ≃
      {a : RetainedRows k w // a.val.1.val≠m-1} := {
    toFun i := ⟨i.val.val,i.property⟩
    invFun a := ⟨⟨a.val,by
      rintro ⟨j,hj⟩
      apply a.property
      have he := congrArg (fun a : RetainedRows k w => a.val.1.val) hj.symm
      exact he.trans ((congrArg Fin.val (physicalOutput_order n hn hg w j)).trans hnm)⟩,a.property⟩
    left_inv := fun i => Subtype.ext (Subtype.ext rfl)
    right_inv := fun i => Subtype.ext rfl
  }
  exact e.trans (gaussScalarRowsEquiv hk hm hmk w)

private def longCost (p : RawIndex) : ℝ :=
  if p.1=0 ∧ p.2.2=0 ∧ 0<p.2.1 then (p.2.1:ℝ)-1 else p.2.1

private def shortCost (p : RawIndex) : ℝ :=
  if p.1=0 ∧ 0<p.2.2 then (p.2.2:ℝ)-1 else p.2.2

private def scalarRadius (L W : ℝ) (p : RawIndex) : ℝ :=
  L^(-longCost p)*W^(-shortCost p)

def gaussVolumeRowRadius {k m : ℕ} {n : Orders k} {hn : n.val≠0}
    {hg : 2≤k-2*n.val} {w : Bool} (B L W : ℝ) (i : GaussVolumeRows n hn hg w) : ℝ :=
  B*(if i.val.val.1.val=m-1 then 1 else scalarRadius L W (rowCoordinates w i.val.val))

def gaussVolumeOutputBox {k m : ℕ} {n : Orders k} {hn : n.val≠0}
    {hg : 2≤k-2*n.val} {w : Bool} (B L W : ℝ) : Set (GaussVolumeRows n hn hg w → ℝ) :=
  WideRibbon.symmetricOutputBox (gaussVolumeRowRadius (m:=m) B L W)

theorem gaussVolumeOutputBox_measurable {k m : ℕ} {n : Orders k} {hn : n.val≠0}
    {hg : 2≤k-2*n.val} {w : Bool} (B L W : ℝ) :
    MeasurableSet (gaussVolumeOutputBox (m:=m) (n:=n) (hn:=hn) (hg:=hg) (w:=w) B L W) := by
  classical
  exact WideRibbon.symmetricOutputBox_measurable _

theorem gaussVolumeRowRadius_formula {k m : ℕ} {n : Orders k} {hn : n.val≠0}
    {hg : 2≤k-2*n.val} {w : Bool} (B L W : ℝ) (a : GaussVolumeRows n hn hg w) :
    let r := a.val.val.1.val
    let i := (rowPair w a.val.val).1
    let j := (rowPair w a.val.val).2
    gaussVolumeRowRadius (m:=m) B L W a =
      if r=m-1 then B
      else if r=0 then
        if j=0 then B*L^(1-(i:ℝ))
        else B*(L^(-(i:ℝ))*W^(1-(j:ℝ)))
      else B*(L^(-(i:ℝ))*W^(-(j:ℝ))) := by
  intro r i j
  have hc : ¬(r=0 ∧ i=0 ∧ j=0) := by
    rintro ⟨h0,h1,h2⟩
    apply a.val.property
    apply rowCoordinates_injective k w
    rw [rowCoordinates_constant]
    change (⟨r,(i,j)⟩ : RawIndex)=⟨0,(0,0)⟩
    rw [h0,h1,h2]
  change B*(if r=m-1 then 1 else scalarRadius L W ⟨r,(i,j)⟩)=_
  by_cases h1 : r=m-1
  · simp [h1]
  by_cases h2 : r=0
  · by_cases h3 : j=0
    · have hi : 0 < i := Nat.pos_of_ne_zero (fun h => hc ⟨h2,h,h3⟩)
      simp [h1,h2,h3,hi,scalarRadius,longCost,shortCost]
    · have hj : 0 < j := Nat.pos_of_ne_zero h3
      simp [h1,h2,h3,hj,scalarRadius,longCost,shortCost]
  · simp [h1,h2,scalarRadius,longCost,shortCost]

private theorem prod_rpow_sum {α : Type} (s : Finset α) (x : ℝ) (hx : 0<x)
    (a : α → ℝ) : (∏ i ∈ s, x^(a i)) = x^(∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,ih, Real.rpow_add hx]

private theorem scalar_radius_prod (k m : ℕ) (hk : 6≤k) (hm : 2≤m) (hmk : 2*m≤k)
    (w : Bool) {L W : ℝ} (hL : 0<L) (hW : 0<W) :
    let G := GaussExponentMargins.G k m
    let Δ := GaussExponentMargins.Delta k m
    (∏ p ∈ rawRows w k m, scalarRadius L W p) =
      if w then L^(-G-Δ+2*(k:ℝ))*W^(-G+Δ+(k:ℝ)^2)
      else L^(-G+(k:ℝ))*W^(-G+(k:ℝ)*((k:ℝ)+1)) := by
  intro G Δ
  rcases gauss_raw_index_amplitude_stage k m hk hm hmk with ⟨_,_,_,_,_,hgL,hgW,hwL,hwW⟩
  unfold scalarRadius
  rw [Finset.prod_mul_distrib, prod_rpow_sum _ _ hL, prod_rpow_sum _ _ hW,
    Finset.sum_neg_distrib,Finset.sum_neg_distrib]
  cases w
  · simp only [longCost,shortCost,hgL,hgW,Bool.false_eq_true,if_false,G]
    congr 2 <;> ring
  · simp only [longCost,shortCost,hwL,hwW,if_true,G,Δ]
    congr 2 <;> ring

theorem gaussVolumeOutputBox_exact_volume {k m : ℕ}
    (hk : 6≤k) (hm : 2≤m) (hmk : 2*m≤k)
    (n : Orders k) (hnm : n.val=m-1) (hn : n.val≠0)
    (hg : 2≤k-2*n.val) (w : Bool) {B L W : ℝ} (hB : 0≤B) (hL : 0<L) (hW : 0<W) :
    let G := GaussExponentMargins.G k m
    let Δ := GaussExponentMargins.Delta k m
    volume (gaussVolumeOutputBox (m:=m) (n:=n) (hn:=hn) (hg:=hg) (w:=w) B L W) =
      ENNReal.ofReal ((2*B)^(dimension k-4) *
        (if w then L^(-G-Δ+2*(k:ℝ))*W^(-G+Δ+(k:ℝ)^2)
        else L^(-G+(k:ℝ))*W^(-G+(k:ℝ)*((k:ℝ)+1)))) := by
  classical
  intro G Δ
  let I := GaussVolumeRows n hn hg w
  let f (i : I) : ℝ := if i.val.val.1.val=m-1 then 1 else scalarRadius L W (rowCoordinates w i.val.val)
  have hpos (i : I) : 0≤gaussVolumeRowRadius (m:=m) B L W i := by
    unfold gaussVolumeRowRadius
    apply mul_nonneg hB
    split
    · norm_num
    · unfold scalarRadius
      positivity
  rw [gaussVolumeOutputBox, WideRibbon.symmetricOutputBox_volume hpos]
  congr 1
  change (∏ i : I, (2:ℝ)*(B*(f i))) = _
  simp only [← mul_assoc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hcardN : Fintype.card I=dimension k-4 := by
    rw [show Fintype.card I = Fintype.card (RetainedRows k w)-4 from embeddingComplement_count _,
      retainedRows_card]
  rw [hcardN]
  rw [← mul_pow]
  congr 1
  let p (i : I) : Prop := i.val.val.1.val≠m-1
  have sub := (Equiv.sumCompl p).prod_comp f
  rw [Fintype.prod_sum_type] at sub
  have hgraph (i : {i : I // ¬p i}) : f i.val=1 := by simp [f,p,not_not.mp i.property]
  have hscalar (i : {i : I // p i}) : f i.val=scalarRadius L W (rowCoordinates w i.val.val.val) := by
    simp only [f,if_neg i.property]
  change (∏ i : {i : I // p i}, f i.val)*(∏ i : {i : I // ¬p i}, f i.val) = ∏ i : I, f i at sub
  rw [show (∏ i : {i : I // ¬p i}, f i.val)=1 by simp [hgraph],mul_one] at sub
  rw [← sub]
  let e := actualScalarRowsEquiv hk hm hmk n hnm hn hg w
  have he := e.prod_comp (fun a => scalarRadius L W a.val)
  have hs : (∏ i : {i : I // p i}, f i.val) = ∏ i : {a // a∈rawRows w k m}, scalarRadius L W i.val := by
    rw [← he]
    exact Finset.prod_congr rfl (fun i _ => hscalar i)
  rw [hs]
  change (∏ i ∈ (rawRows w k m).attach, scalarRadius L W i.val) = _
  rw [Finset.prod_attach, scalar_radius_prod k m hk hm hmk w hL hW]

end PaperI.GaussVolume
