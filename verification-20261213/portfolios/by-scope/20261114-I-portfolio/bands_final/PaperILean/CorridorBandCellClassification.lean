import PaperILean.CorridorBandActualCorridors

/-! Classifying every actual leaf of the joint partition. -/

namespace PaperI.CorridorBands

open Set MeasureTheory
open PaperI.BoundedCharacteristic

noncomputable section

def IsBandedPiece (C E : Set Plane) (d : Plane → ℝ) (wstar c CP τ T U : ℝ) : Prop :=
  C = ∅ ∨ (∃ q, C = {q}) ∨ Nonempty (ActualBandArc C E d) ∨
    Nonempty (ActualBandedCorridor C E d wstar c CP τ T U)

theorem classify_selected_piece
    (hCell : PublishedFiniteConnectedCover) {α : Type} [Fintype α]
    {A : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)} (hA : HasPolynomialSignDescription A)
    {d : (α → ℝ) → Plane → ℝ} {n : ℕ} {gap : Bool}
    (F : SlotProfile α (RankedFiberCell A n gap)) (R : SelectedBaseData α F (fieldGraph d))
    (p : α → ℝ) {E : Set Plane} {wstar c CP τ T U : ℝ} {N J : ℕ}
    (hAE : closure (planeFiber A p) ⊆ E) (hT : 2 ≤ T) (hU : 0 ≤ U) (hstar : 0 ≤ wstar)
    (hc : ContinuousOn (d p) E) (hd : ∀ q ∈ closure (planeFiber A p), |d p q| ≤ T)
    (hu : ∀ q ∈ planeFiber A p, ∃ u : ℝ, HasDerivAt (fun t => d p (t,q.2)) u q.1 ∧ |u| ≤ U)
    (hxy : ∀ q ∈ planeFiber A p, |q.1| ≤ T ∧ |q.2| ≤ T)
    (i : SelectedCellIndex R N J) :
    IsBandedPiece (slotPiece (RankedFiberCell A n gap) p
      (selectCellBase (bandTokenCutoffs wstar c CP τ T) p i)) E (d p) wstar c CP τ T U := by
  let cts := bandTokenCutoffs (N := N) (J := J) wstar c CP τ T
  let B := selectCellBase cts p i
  let C := slotPiece (RankedFiberCell A n gap) p B
  change IsBandedPiece C E (d p) wstar c CP τ T U
  have hsub (S : Set ℝ) : slotPiece (RankedFiberCell A n gap) p S ⊆ planeFiber A p := by
    intro q hq
    exact rankedFiberCell_subset A n gap hq.1
  have hBnd : scalarProjectionFiber F.B p ⊆ Icc (-T) T := by
    intro z hz
    obtain ⟨y,hy⟩ := (F.domain p z).mp hz
    have hq : (y,z) ∈ planeFiber A p := rankedFiberCell_subset A n gap hy
    exact abs_le.mp (hxy _ hq).2
  have bounded_sides (z : ℝ) (hz : z ∈ scalarProjectionFiber F.B p) :
      |F.left p z| ≤ T ∧ |F.right p z| ≤ T := by
    have hv : scalarProjectionFiber A (Sum.elim p (fun _ => z)) ⊆ Icc (-T) T :=
      fun y hy => abs_le.mp (hxy (y,z) hy).1
    exact ⟨(slotWidth_bound hCell hA F p hz hv).1,(slotWidth_bound hCell hA F p hz hv).2.1⟩
  have singletonBase (z : ℝ) (hB : B = {z}) (hz : z ∈ scalarProjectionFiber F.B p) :
      IsBandedPiece C E (d p) wstar c CP τ T U := by
    have hh := slotPiece_of_singleton_base hCell hA gap F p z hz
    cases gap
    · exact Or.inr (Or.inl ⟨_, by simpa only [C,hB] using hh⟩)
    · obtain ⟨hlt,he⟩ := hh
      have hh : horizontalArc z (F.left p z) (F.right p z) ⊆ planeFiber A p := he ▸ hsub {z}
      have hArc := actualHorizontalArc (d := d p) hlt hh hAE
      exact Or.inr (Or.inr (Or.inl (by simpa only [C,hB,he] using hArc)))
  by_cases hnon : B.Nonempty
  · rcases i with i | ⟨s,b,j,k⟩
    · obtain ⟨z,hz⟩ := R.exceptionalShape p i hnon
      change B = {z} at hz
      have hz' : z ∈ scalarProjectionFiber F.B p := by
        have hh : z ∈ B := hz.symm ▸ mem_singleton _
        exact hh.1.1
      exact singletonBase z hz hz'
    · let q := Sum.elim p (cts b)
      have hpiece (z : ℝ) (hz : z ∈ B) :=
        (selectedBase_realize hCell hA F p (d := d) s (bandTokenGate b) (cts b)).mp
          (rankedFiberCell_subset (selectedBase F (fieldGraph d) s (bandTokenGate b)) j.val k hz)
      have hBsub : B ⊆ scalarProjectionFiber F.B p := fun z hz => F.subset (hpiece z hz).1.1
      have hshape := R.regularShape s (bandTokenGate b) q (j,k) hnon
      cases k
      · obtain ⟨z,hz⟩ := hshape
        change B = {z} at hz
        exact singletonBase z hz (hBsub (hz.symm ▸ mem_singleton _))
      · obtain ⟨a,z,haz,hB⟩ := hshape
        change B = Ioo a z at hB
        have hB' : Ioo a z ⊆ scalarProjectionFiber F.B p := fun _ ht => hBsub (hB.symm ▸ ht)
        have hsigns (t : ℝ) (ht : t ∈ Ioo a z) := (hpiece t (hB.symm ▸ ht)).1
        have hgood : Ioo a z ⊆ scalarProjectionFiber F.regular p := fun t ht => (hsigns t ht).1
        have hsign (k : Fin 4) : OneDerivativeSign (slotScalarFunction F p k) (Ioo a z) :=
          oneDerivativeSign_of_polarity (s k) fun t ht =>
            (slotSignLocus_realize hCell hA F p (hgood ht) s).mp (hsigns t ht) k
        have hleft := (slotScalarFunction_analytic F p 0).mono hgood
        have hright := (slotScalarFunction_analytic F p 1).mono hgood
        have hpr : Ioo a z ⊆ Icc (-T) T := hB'.trans hBnd
        have hbnd : ∀ t ∈ Ioo a z, |F.left p t| ≤ T ∧ |F.right p t| ≤ T :=
          fun t ht => bounded_sides t (hB' ht)
        have hBand (t : ℝ) (ht : t ∈ Ioo a z) : widthResidual wstar c CP τ T
            (corridorWidth (F.left p) (F.right p) t) (corridorResidual (d p) (F.left p) (F.right p) t)
            (bandTokenIndex b) := (bandTokenGate_spec ..).mp (hpiece t (hB.symm ▸ ht)).2
        have hshape := slotPiece_of_open_base hCell hA gap F p hB'
        cases gap
        · change slotPiece (RankedFiberCell A n false) p (Ioo a z) = graphArc a z (F.left p) at hshape
          have hArc := actualGraphArc (f := F.left p) haz hleft (hsign 0) (fun t ht => (hbnd t ht).1)
            (hshape ▸ hsub (Ioo a z)) hAE hc
          exact Or.inr (Or.inr (Or.inl (by simpa only [C,hB,hshape] using hArc)))
        · obtain ⟨hlt,he⟩ := hshape
          have hC := actualOpenCorridor (l := F.left p) (r := F.right p)
            haz hT hU hstar (he ▸ hsub (Ioo a z)) hAE hc hd hu
            hleft hright (hsign 0) (hsign 1) (hsign 2) (hsign 3) hlt hbnd hpr (bandTokenIndex b) hBand
          exact Or.inr (Or.inr (Or.inr (by simpa only [C,hB,he] using hC)))
  · left
    rw [not_nonempty_iff_eq_empty] at hnon
    simp only [C,slotPiece,hnon,preimage_empty,inter_empty]

end

end PaperI.CorridorBands
