import PaperILean.StrongAtlasFixedQuotient

/-! The normal-order sum and exact graph-row count in the two literal
strong-atlas lists. The deleted global constant has normal order zero. -/

noncomputable section

namespace PaperI.StrongAtlas

open StrongAtlasFixedInjectivity StrongAtlasFixedQuotientInterfaces StrongAtlasOutputCount

local instance (w : Bool) (d : ℕ) : Fintype (BoundIndex w d) := by
  cases w
  · exact Fintype.ofEquiv _ (ordinaryIndexEquiv d).symm
  · exact Fintype.ofEquiv _ (weightedIndexEquiv d).symm

local instance (w : Bool) (D : ℕ) : Fintype (GraphIndex w D) := by
  cases w
  · exact Fintype.ofEquiv _ (ordinaryGraphEquiv D).symm
  · exact Fintype.ofEquiv _ (weightedGraphEquiv D).symm

local instance (w : Bool) (D : ℕ) : Fintype (TaggedRows w D) := by
  unfold TaggedRows
  infer_instance

private def taggedOrder {w D} : TaggedRows w D → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 2
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr p)) => p.1.val

private theorem taggedToSelected_order (w : Bool) (D : ℕ) (s : TaggedRows w D) :
    (taggedToSelected w D s).val.1 = taggedOrder s := by
  rcases s with s | (s | (s | s)) <;> rfl

private theorem boundIndex_card (w : Bool) (d : ℕ) :
    Fintype.card (BoundIndex w d) = (d+1)^2 := by
  cases w
  · rw [Fintype.card_congr (ordinaryIndexEquiv d),card_ordinary]
  · rw [Fintype.card_congr (weightedIndexEquiv d),card_weighted]

private theorem graphIndex_card (w : Bool) (D : ℕ) (hD : 6 ≤ D) :
    Fintype.card (GraphIndex w D) = (D-2)^2+2 := by
  cases w
  · rw [Fintype.card_congr (ordinaryGraphEquiv D),card_graph D hD]
  · rw [Fintype.card_congr (weightedGraphEquiv D),card_weighted_graph D hD]

theorem strong_atlas_graph_row_card (w : Bool) (D : ℕ) (hD : 6 ≤ D) :
    (Finset.univ.filter (fun r : SelectedRow w D => r.val.1 = 1)).card = (D-2)^2+2 := by
  classical
  let e : {r : SelectedRow w D // r.val.1 = 1} ≃ GraphIndex w D :=
    { toFun := fun r => ⟨r.val.val.2, by
        have h : selectedRow w D r.val.val.1 r.val.val.2.1 r.val.val.2.2 := r.val.property
        simpa [selectedRow,r.property] using h⟩
      invFun := fun a => ⟨⟨(1,a.val), Or.inr (Or.inr (Or.inl ⟨rfl,a.property⟩))⟩,rfl⟩
      left_inv := fun r => Subtype.ext (Subtype.ext (Prod.ext r.property.symm rfl))
      right_inv := fun _ => rfl }
  exact (Fintype.card_subtype (fun r : SelectedRow w D => r.val.1 = 1)).symm.trans
    ((Fintype.card_congr e).trans (graphIndex_card w D hD))

theorem strong_atlas_selected_normal_sum (w : Bool) (D : ℕ) (hD : 6 ≤ D) :
    (∑ r : SelectedRow w D, r.val.1) =
      3*(D-2)^2+2 + ∑ r ∈ Finset.Icc 3 (D/2), r*(D-2*r+1)^2 := by
  have htag (s : TaggedRows w D) :
      (((selectedTaggedEquiv w D).symm s).val : ℕ × ℕ × ℕ).1 = taggedOrder s := by
    change (taggedToSelected w D s).val.1 = _
    exact taggedToSelected_order _ _ _
  have hh :
      (∑ s : HigherOrder D, ∑ _ : BoundIndex w (D-2*s.val), s.val) =
        ∑ r ∈ Finset.Icc 3 (D/2), r*(D-2*r+1)^2 := by
    calc
      _ = ∑ s : HigherOrder D, s.val*(D-2*s.val+1)^2 := by
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,boundIndex_card,Nat.mul_comm]
        simp
      _ = _ := (Finset.sum_subtype _ (fun _ => Iff.rfl) (fun r : ℕ => r*(D-2*r+1)^2)).symm
  calc
    _ = ∑ s : TaggedRows w D, taggedOrder s :=
      Fintype.sum_equiv (selectedTaggedEquiv w D).symm (fun s => taggedOrder s) (fun r => r.val.1)
        (fun s => (htag s).symm) |>.symm
    _ = (D-3+1)^2*2 + ((D-2)^2+2) +
        ∑ r ∈ Finset.Icc 3 (D/2), r*(D-2*r+1)^2 := by
      simp only [TaggedRows,Fintype.sum_sum_type,taggedOrder,Finset.sum_const_zero,zero_add,
        Fintype.sum_sigma]
      rw [hh]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,boundIndex_card,
        graphIndex_card _ _ hD,mul_one,add_assoc,Nat.cast_id]
    _ = _ := by
      rw [show D-3+1=D-2 by omega]
      ring

end PaperI.StrongAtlas
