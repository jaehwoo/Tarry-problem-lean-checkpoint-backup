import PaperILean.VerticalRibbonWeightedScalarProduct
import PaperILean.StrongAtlasLiteralCounts

/-! Transport the weighted scalar factor onto the literal base and lifted
native output rows. The graph product is kept on its own typed factor. -/

noncomputable section
namespace PaperI.VerticalRibbon

open scoped BigOperators Classical
open StrongAtlas StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open StrongAtlasFixedQuotient (constantRow)
open StrongAtlasFixedQuotientInterfaces StrongAtlasOutputCount
open ScalarBlockAssembly ParentScalarRowCounts
open DifferentiationCoefficientChange (HIndex degree)

local instance weightedNativeSplitBoundFintype (d : ℕ) : Fintype (BoundIndex true d) :=
  Fintype.ofEquiv _ (weightedIndexEquiv d).symm

local instance weightedNativeSplitGraphFintype (d : ℕ) : Fintype (GraphIndex true d) :=
  Fintype.ofEquiv _ (weightedGraphEquiv d).symm

local instance weightedNativeSplitTaggedRowsFintype (d : ℕ) : Fintype (TaggedRows true d) := by
  unfold TaggedRows
  infer_instance

def verticalWeightedGraphProduct (D : ℕ) (L W e : ℝ) : ℝ :=
  ∏ a : GraphIndex true D, graphVerticalWidth true D L W e a.val.1 a.val.2

private theorem boundIndexProduct (d : ℕ) (f : ℕ × ℕ → ℝ) :
    (∏ a : BoundIndex true d, f a.val) = ∏ a : WeightedIndex d, f a.val :=
  Fintype.prod_equiv (weightedIndexEquiv d) _ _ (fun _ => rfl)

private theorem weightedSelectedRow_product (d : ℕ) (L W e : ℝ) (top : ℕ × ℕ → ℝ) :
    (∏ a : SelectedRow true d, if a.val.1=0 then top a.val.2 else
          if a.val.1=1 then graphVerticalWidth true d L W e a.val.2.1 a.val.2.2
          else boundedVerticalWidth L W a.val.2.1 a.val.2.2) =
      ((∏ a : WeightedIndex d, top a.val) *
        (∏ a : WeightedIndex (d-3), boundedVerticalWidth L W a.val.1 a.val.2) *
        (∏ a : WeightedHigherRows d, boundedVerticalWidth L W a.2.val.1 a.2.val.2)) *
        verticalWeightedGraphProduct d L W e := by
  let f (p : ℕ × ℕ) := boundedVerticalWidth L W p.1 p.2
  let src : SelectedRow true d → ℝ := fun a =>
    if a.val.1=0 then top a.val.2 else
    if a.val.1=1 then graphVerticalWidth true d L W e a.val.2.1 a.val.2.2 else f a.val.2
  let tgt : TaggedRows true d → ℝ
    | .inl a => top a.val
    | .inr (.inl a) => f a.val
    | .inr (.inr (.inl a)) => graphVerticalWidth true d L W e a.val.1 a.val.2
    | .inr (.inr (.inr a)) => f a.2.val
  have he (a : TaggedRows true d) : tgt a = src ((selectedTaggedEquiv true d).symm a) := by
    change tgt a = src (taggedToSelected true d a)
    rcases a with a | (a | (a | ⟨j,a⟩))
    · simp [tgt,src,taggedToSelected]
    · simp [tgt,src,taggedToSelected]
    · simp [tgt,src,taggedToSelected]
    · have hj := (Finset.mem_Icc.mp j.property).1
      simp [tgt,src,taggedToSelected,show j.val≠0 by omega,show j.val≠1 by omega]
  change (∏ a, src a) = _
  rw [← Fintype.prod_equiv (selectedTaggedEquiv true d).symm tgt src he]
  simp only [TaggedRows,Fintype.prod_sum_type,Fintype.prod_sigma,tgt]
  simp_rw [boundIndexProduct]
  simp only [verticalWeightedGraphProduct, WeightedHigherRows, Fintype.prod_sigma]
  dsimp only [f]
  ac_rfl

private def weightedTrimNonconstant (d : ℕ) :
    {a : WeightedIndex d // a.val ≠ (0,0)} ≃ WeightedCriticalIndex d where
  toFun a := ⟨a.val.val,⟨a.val.property,by simpa using a.property⟩⟩
  invFun a := ⟨⟨a.val,a.property.1⟩,by simpa using a.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem weightedCriticalProduct (d : ℕ) (f : ℕ × ℕ → ℝ) :
    (∏ a : WeightedIndex d, if a.val=(0,0) then 1 else f a.val) =
      ∏ a : WeightedCriticalIndex d, f a.val := by
  let p (a : WeightedIndex d) := a.val ≠ (0,0)
  let g (a : WeightedIndex d) := if a.val=(0,0) then 1 else f a.val
  have h := Fintype.prod_subtype_mul_prod_subtype p g
  have hpos (a : {a : WeightedIndex d // p a}) : g a.val=f a.val.val := if_neg a.property
  have hneg (a : {a : WeightedIndex d // ¬p a}) : g a.val=1 := if_pos (not_not.mp a.property)
  rw [show (∏ a : {a : WeightedIndex d // ¬p a}, g a.val)=1 by simp [hneg],mul_one] at h
  have he := Fintype.prod_equiv (weightedTrimNonconstant d)
    (fun a => f a.val.val) (fun a => f a.val) (fun _ => rfl)
  calc
    (∏ a, g a) = ∏ a : {a : WeightedIndex d // p a}, g a.val := h.symm
    _ = _ := by simpa only [hpos] using he

private theorem weightedCritical_finsetProduct (d : ℕ) (f : ℕ × ℕ → ℝ) :
    (∏ a : WeightedCriticalIndex d, f a.val) = ∏ a ∈ weightedParentRows d 2, f a := by
  refine (Finset.prod_subtype _ (fun a => ?_) f).symm
  rcases a with ⟨i,j⟩
  simp [weightedParentRows,WeightedCriticalIndex,JetIndexClosure.Iw,Finset.mem_erase, and_comm]

private theorem weightedBaseParent_product (k : ℕ) {L W : ℝ} (hL : 0<L) (hW : 0<W) :
    (∏ a : WeightedIndex k, if a.val=(0,0) then 1 else parentVerticalWidth L W a.val.1 a.val.2) =
      (∏ a : WeightedCriticalIndex k, boundedVerticalWidth L W a.val.1 a.val.2) *
      (∏ a ∈ weightedParentRows k 2, verticalParentAmplitude L W a) := by
  rw [weightedCriticalProduct k (fun a => parentVerticalWidth L W a.1 a.2)]
  simp_rw [parentVerticalWidth_eq_weight hL hW]
  rw [Finset.prod_mul_distrib,weightedCritical_finsetProduct]

theorem baseVerticalWeightedRowWidth_product {k : ℕ} (hk : 6≤k)
    {L W : ℝ} (hL : 0<L) (hW : 0<W) (e : ℝ) :
    (∏ a : MonomialIndex k, baseVerticalRowWidth true k hk L W e a) =
      weightedVerticalScalarProduct k 2 L W * verticalWeightedGraphProduct k L W e := by
  let g (p : ℕ×ℕ) := if p=(0,0) then 1 else parentVerticalWidth L W p.1 p.2
  let f (a : SelectedRow true k) :=
    if a.val.1=0 then g a.val.2 else
    if a.val.1=1 then graphVerticalWidth true k L W e a.val.2.1 a.val.2.2
    else boundedVerticalWidth L W a.val.2.1 a.val.2.2
  have hf0 : f (constantRow true k)=1 := rfl
  let w (a : SelectedRow true k) :=
    if a.val.1=0 then parentVerticalWidth L W a.val.2.1 a.val.2.2 else
    if a.val.1=1 then graphVerticalWidth true k L W e a.val.2.1 a.val.2.2
    else boundedVerticalWidth L W a.val.2.1 a.val.2.2
  have hf (a : SelectedRow true k) (ha : a ≠ constantRow true k) : w a = f a := by
    by_cases h : a.val.1=0
    · have hj : a.val.2≠(0,0) := by
        intro hz
        exact ha (Subtype.ext (Prod.ext h hz))
      simp only [w,f,g,if_pos h,if_neg hj]
    · simp [w,f,h]
  have hE := Fintype.prod_equiv (baseVerticalRows true k hk) (baseVerticalRowWidth true k hk L W e)
    (fun a => w a.val) (fun _ => rfl)
  rw [hE]
  change (∏ a : RetainedRows true k, w a.val) = _
  rw [← Finset.prod_subtype (Finset.univ.erase (constantRow true k)) (fun a => by simp) w]
  have hs : (∏ a ∈ Finset.univ.erase (constantRow true k), w a) = ∏ a : SelectedRow true k, f a := by
    calc
      _ = ∏ a ∈ Finset.univ.erase (constantRow true k), f a :=
        Finset.prod_congr rfl (fun a ha => hf a (Finset.ne_of_mem_erase ha))
      _ = _ := Finset.prod_erase _ hf0
  rw [hs]
  change (∏ a : SelectedRow true k, if a.val.1=0 then g a.val.2 else
    if a.val.1=1 then graphVerticalWidth true k L W e a.val.2.1 a.val.2.2
    else boundedVerticalWidth L W a.val.2.1 a.val.2.2) = _
  rw [weightedSelectedRow_product,show
    (∏ a : WeightedIndex k, g a.val)=_ from weightedBaseParent_product k hL hW]
  unfold weightedVerticalScalarProduct
  let e0 : ScalarBlockAssembly.WeightedRows k 2 ≃ WeightedTrimmedPhase k :=
    Equiv.cast (by simp [ScalarBlockAssembly.WeightedRows])
  have h0 := Fintype.prod_equiv e0 (fun a => boundedVerticalWidth L W
    (weightedPair k 2 a).1 (weightedPair k 2 a).2)
    (fun a => boundedVerticalWidth L W
    (weightedTrimmedPair k a).1 (weightedTrimmedPair k a).2) (by
      intro a
      simp [e0,weightedPair]; rfl)
  rw [h0]
  simp only [WeightedTrimmedPhase, weightedTrimmedPair, Fintype.prod_sum_type,
    Sum.elim_inl, Sum.elim_inr]
  ac_rfl

private def zeroLowerParentEquiv (k r : ℕ) (hr : 1≤r) :
    {a : ParentLiftOutputCount.LowerRows k r // a.val.1.val=0} ≃
      ↥(weightedParentRows k (r+2)) where
  toFun a := ⟨a.val.val.2.val,by
    simp only [weightedParentRows,if_neg (by omega : r+2≠2),Finset.mem_erase]
    exact ⟨fun h => a.val.property ⟨a.property,h⟩,
      (mem_triangleRows k _ _).mpr (by simpa only [a.property,Nat.sub_zero] using a.val.val.2.property)⟩⟩
  invFun a := by
    have ha : a.val∈(triangleRows k).erase (0,0) := by
      simpa only [weightedParentRows,if_neg (by omega : r+2≠2)] using a.property
    have hx := Finset.mem_erase.mp ha
    have hn : a.val.1+a.val.2≤k := (mem_triangleRows k _ _).mp hx.2
    exact ⟨⟨⟨⟨0,by omega⟩,⟨a.val,by simpa using hn⟩⟩,fun h => hx.1 h.2⟩,rfl⟩
  left_inv a := by
    rcases a with ⟨⟨⟨⟨j,hj⟩,⟨p,hp⟩⟩,hna⟩,hz⟩
    change j=0 at hz
    subst j
    rfl
  right_inv _ := rfl

private theorem weightedLowerParent_amplitude (k r : ℕ) (hr : 1≤r) (L W : ℝ) :
    (∏ a : ParentLiftOutputCount.LowerRows k r,
      if a.val.1.val=0 then verticalParentAmplitude L W a.val.2.val else 1) =
      ∏ a ∈ weightedParentRows k (r+2), verticalParentAmplitude L W a := by
  let p (a : ParentLiftOutputCount.LowerRows k r) := a.val.1.val=0
  let f (a : ParentLiftOutputCount.LowerRows k r) := if p a then verticalParentAmplitude L W a.val.2.val else 1
  have hsplit := Fintype.prod_subtype_mul_prod_subtype p f
  have hyes (a : {a : ParentLiftOutputCount.LowerRows k r // p a}) :
      f a.val=verticalParentAmplitude L W a.val.val.2.val := if_pos a.property
  have hno (a : {a : ParentLiftOutputCount.LowerRows k r // ¬p a}) : f a.val=1 := if_neg a.property
  rw [show (∏ a : {a : ParentLiftOutputCount.LowerRows k r // ¬p a}, f a.val)=1 by simp [hno],
    mul_one] at hsplit
  have hraw := Fintype.prod_equiv (zeroLowerParentEquiv k r hr)
    (fun a => verticalParentAmplitude L W a.val.val.2.val)
    (fun a => verticalParentAmplitude L W a.val) (fun _ => rfl)
  change (∏ a, f a) = _
  rw [← hsplit]
  simp only [hyes]
  exact hraw.trans (Finset.prod_subtype _ (fun _ => Iff.rfl)
    (verticalParentAmplitude L W)).symm

private theorem weightedLowerNative_product (k r : ℕ) (hr : 1≤r) (hrk : r≤k)
    {L W : ℝ} (hL : 0<L) (hW : 0<W) :
    (∏ a : HIndex k r,
      if a.val 0=0 then parentVerticalWidth L W (a.val 1) (a.val 2)
      else boundedVerticalWidth L W (a.val 1) (a.val 2)) =
      (∏ a : ParentLiftOutputCount.LowerRows k r,
        boundedVerticalWidth L W a.val.2.val.1 a.val.2.val.2) *
      (∏ a ∈ weightedParentRows k (r+2), verticalParentAmplitude L W a) := by
  let src (a : HIndex k r) := if a.val 0=0 then parentVerticalWidth L W (a.val 1) (a.val 2)
    else boundedVerticalWidth L W (a.val 1) (a.val 2)
  let dst (a : ParentLiftOutputCount.LowerRows k r) :=
    if a.val.1.val=0 then parentVerticalWidth L W a.val.2.val.1 a.val.2.val.2
    else boundedVerticalWidth L W a.val.2.val.1 a.val.2.val.2
  have he := Fintype.prod_equiv (ParentLiftOutputCount.retainedLowerEquiv k r hrk) src dst
    (fun a => rfl)
  change (∏ a, src a) = _
  rw [he]
  have ht (a : ParentLiftOutputCount.LowerRows k r) :
      dst a = boundedVerticalWidth L W a.val.2.val.1 a.val.2.val.2 *
        (if a.val.1.val=0 then verticalParentAmplitude L W a.val.2.val else 1) := by
    by_cases ha : a.val.1.val=0
    · simp only [dst,if_pos ha]
      exact parentVerticalWidth_eq_weight hL hW _ _
    · simp only [dst,if_neg ha,mul_one]
  simp_rw [ht]
  rw [Finset.prod_mul_distrib,weightedLowerParent_amplitude k r hr]

theorem liftedVerticalWeightedRowWidth_product {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r)
    {L W : ℝ} (hL : 0<L) (hW : 0<W) (e : ℝ) :
    (∏ a : MonomialIndex k, liftedVerticalRowWidth true k r hr hrk hD L W e a) =
      weightedVerticalScalarProduct k (r+2) L W * verticalWeightedGraphProduct (k-r) L W e := by
  let f : SelectedRow true (k-r) ⊕ HIndex k r → ℝ
    | .inl a => if a.val.1=1 then graphVerticalWidth true (k-r) L W e a.val.2.1 a.val.2.2
      else boundedVerticalWidth L W a.val.2.1 a.val.2.2
    | .inr a => if a.val 0=0 then parentVerticalWidth L W (a.val 1) (a.val 2)
      else boundedVerticalWidth L W (a.val 1) (a.val 2)
  have hE := Fintype.prod_equiv (liftedVerticalRows true k r hr hrk hD)
    (liftedVerticalRowWidth true k r hr hrk hD L W e) f (by
      intro a
      unfold liftedVerticalRowWidth
      cases liftedVerticalRows true k r hr hrk hD a <;> rfl)
  rw [hE,Fintype.prod_sum_type]
  change
    (∏ a : SelectedRow true (k-r), if a.val.1=1 then graphVerticalWidth true (k-r) L W e a.val.2.1 a.val.2.2
      else boundedVerticalWidth L W a.val.2.1 a.val.2.2) *
    (∏ a : HIndex k r, if a.val 0=0 then parentVerticalWidth L W (a.val 1) (a.val 2)
      else boundedVerticalWidth L W (a.val 1) (a.val 2)) = _
  have hx (a : SelectedRow true (k-r)) :
    (if a.val.1=1 then graphVerticalWidth true (k-r) L W e a.val.2.1 a.val.2.2
      else boundedVerticalWidth L W a.val.2.1 a.val.2.2) =
    if a.val.1=0 then boundedVerticalWidth L W a.val.2.1 a.val.2.2 else
    if a.val.1=1 then graphVerticalWidth true (k-r) L W e a.val.2.1 a.val.2.2
      else boundedVerticalWidth L W a.val.2.1 a.val.2.2 := by
    by_cases h : a.val.1=0 <;> simp [h]
  rw [show _ = _ from Finset.prod_congr rfl (fun a _ => hx a),
      weightedSelectedRow_product (k-r) L W e (fun p => boundedVerticalWidth L W p.1 p.2),
      weightedLowerNative_product k r hr hrk hL hW]
  unfold weightedVerticalScalarProduct
  have hm2 : r+2≠2 := by omega
  have hD' : k-(r+2)+2=k-r := by omega
  have hr' : r+2-2=r := by omega

  let eq0 : ScalarBlockAssembly.WeightedRows k (r+2) =
      (WeightedPhase (k-(r+2)+2) ⊕ ParentLiftOutputCount.LowerRows k (r+2-2)) :=
    by simp only [ScalarBlockAssembly.WeightedRows,if_neg hm2]
  let Wp (d r' : ℕ) := ∏ a : WeightedPhase d ⊕ ParentLiftOutputCount.LowerRows k r',
    boundedVerticalWidth L W
      (Sum.elim (weightedPhasePair d) (lowerPair k r') a).1
      (Sum.elim (weightedPhasePair d) (lowerPair k r') a).2
  have hEq : (∏ a : ScalarBlockAssembly.WeightedRows k (r+2), boundedVerticalWidth L W
      (weightedPair k (r+2) a).1 (weightedPair k (r+2) a).2) = Wp (k-(r+2)+2) (r+2-2) := by
    apply Fintype.prod_equiv (Equiv.cast eq0)
    intro a
    simp only [weightedPair,dif_neg hm2,Equiv.cast_apply]
  rw [hEq,hD',hr']
  unfold Wp
  simp only [WeightedPhase,weightedPhasePair,lowerPair,Fintype.prod_sum_type,
    Sum.elim_inl,Sum.elim_inr]
  ac_rfl


end PaperI.VerticalRibbon
