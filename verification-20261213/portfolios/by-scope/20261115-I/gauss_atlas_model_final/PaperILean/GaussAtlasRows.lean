import PaperILean.NormalFiltrationComplete
import PaperILean.StrongAtlasActualVariations

/-! The literal complete Gauss rows in the original normal-filtration gauge.
The graph block has the same indices as order m−1, for either chart. -/

noncomputable section
namespace PaperI.GaussAtlas

open NormalFiltrationComplete StrongAtlasActualConstantColumn

abbrev Rows (k : ℕ) := GridNormalRows k

def rowPair {k : ℕ} (w : Bool) (a : Rows k) : ℕ × ℕ :=
  if w then (weightedRowEquiv k a).2.val else (a.2.1.val,a.2.2.val)

theorem rowPair_false {k : ℕ} (a : Rows k) :
    rowPair false a = (a.2.1.val,a.2.2.val) := rfl

theorem rowPair_true {k : ℕ} (a : Rows k) :
    rowPair true a = (weightedRowEquiv k a).2.val := rfl

private theorem weighted_order {k : ℕ} (a : Rows k) :
    (weightedRowEquiv k a).1 = a.1 := rfl

theorem rowPair_bounds {k : ℕ} (w : Bool) (a : Rows k) :
    if w then (rowPair w a).1 + 2*(rowPair w a).2 ≤ 2*(k-2*a.1.val)
    else (rowPair w a).1 ≤ k-2*a.1.val ∧ (rowPair w a).2 ≤ k-2*a.1.val := by
  cases w
  · simpa only [Bool.false_eq_true, if_false, rowPair_false, Fin.is_lt] using
      (show a.2.1.val ≤ k-2*a.1.val ∧ a.2.2.val ≤ k-2*a.1.val from
        ⟨by omega, by omega⟩)
  · simpa only [if_true, rowPair_true, weighted_order] using (weightedRowEquiv k a).2.property

theorem rowPair_totalOrder {k : ℕ} (w : Bool) (a : Rows k) :
    (rowPair w a).1 + (rowPair w a).2 ≤ 2*k := by
  obtain h := rowPair_bounds w a
  cases w
  · have : (rowPair false a).1 ≤ k-2*a.1.val ∧ (rowPair false a).2 ≤ k-2*a.1.val := h
    omega
  · have : (rowPair true a).1 + 2*(rowPair true a).2 ≤ 2*(k-2*a.1.val) := h
    omega

def highGraphRow {k : ℕ} (n : Orders k) (w : Bool) (a : Rows k) : Rows k :=
  if h : n.val < a.1.val then
    if w then
      (weightedRowEquiv k).symm ⟨n, ⟨rowPair true a, by
        have hp : (rowPair true a).1+2*(rowPair true a).2 ≤ 2*(k-2*a.1.val) :=
          rowPair_bounds true a
        omega⟩⟩
    else
      ⟨n, ⟨⟨a.2.1.val, by omega⟩, ⟨a.2.2.val, by omega⟩⟩⟩
  else a

private theorem weighted_order_symm {k : ℕ} (a : WeightedNormalRows k) :
    ((weightedRowEquiv k).symm a).1 = a.1 := by
  rw [← weighted_order ((weightedRowEquiv k).symm a),Equiv.apply_symm_apply]

theorem highGraphRow_order {k : ℕ} (n : Orders k) (w : Bool) (a : Rows k)
    (h : n.val < a.1.val) : (highGraphRow n w a).1 = n := by
  unfold highGraphRow
  rw [dif_pos h]
  cases w
  · rfl
  · simp only [if_true, weighted_order_symm]

theorem highGraphRow_pair {k : ℕ} (n : Orders k) (w : Bool) (a : Rows k)
    (h : n.val < a.1.val) : rowPair w (highGraphRow n w a) = rowPair w a := by
  unfold highGraphRow
  rw [dif_pos h]
  cases w
  · rfl
  · let v : WeightedNormalRows k := ⟨n, ⟨rowPair true a, by
        have hp : (rowPair true a).1+2*(rowPair true a).2 ≤ 2*(k-2*a.1.val) := rowPair_bounds true a
        omega⟩⟩
    change ((weightedRowEquiv k) ((weightedRowEquiv k).symm v)).2.val = v.2.val
    exact congrArg (fun e : WeightedNormalRows k => e.2.val) ((weightedRowEquiv k).apply_symm_apply v)

def constantRow (k : ℕ) (w : Bool) : Rows k :=
  if w then (weightedRowEquiv k).symm ⟨0, ⟨(0,0), by simp⟩⟩ else ⟨0, (0,0)⟩

theorem constantRow_order (k : ℕ) (w : Bool) : (constantRow k w).1 = 0 := by
  cases w
  · rfl
  · simp only [constantRow,if_true,weighted_order_symm]

theorem constantRow_pair (k : ℕ) (w : Bool) : rowPair w (constantRow k w) = (0,0) := by
  cases w
  · rfl
  · simp only [constantRow,if_true,rowPair_true]
    exact congrArg (fun e : WeightedNormalRows k => e.2.val) ((weightedRowEquiv k).apply_symm_apply _)

abbrev RetainedRows (k : ℕ) (w : Bool) := {a : Rows k // a ≠ constantRow k w}

def retainedRowsEquiv (k : ℕ) (w : Bool) :
    RetainedRows k w ≃ MonomialIndex k := by
  classical
  let e := fullRowEquiv k
  let d := StrongAtlasFixedQuotientInterfaces.zeroIndex k
  let t : Equiv.Perm (IteratedNormalFiltrationBasis.FullIndex k) :=
    Equiv.swap (e.symm (constantRow k w)) d
  let q : {a : Rows k // a ≠ constantRow k w} ≃
      {a : IteratedNormalFiltrationBasis.FullIndex k // a ≠ d} :=
    (e.symm.trans t).subtypeEquiv (by
      intro a
      change (a ≠ constantRow k w) ↔ t (e.symm a) ≠ d
      rw [← show t (e.symm (constantRow k w)) = d from Equiv.swap_apply_left _ _,
        t.injective.ne_iff,e.symm.injective.ne_iff])
  exact q.trans (StrongAtlasFixedQuotientInterfaces.nonconstantIndexEquiv k).symm

theorem retainedRows_card (k : ℕ) (w : Bool) :
    Fintype.card (RetainedRows k w) = dimension k :=
  (Fintype.card_congr (retainedRowsEquiv k w)).trans (card_monomialIndex k)

end PaperI.GaussAtlas
