import PaperILean.CommonNullPartition

/-! Retain the original ranked slot, analytic midpoint, exact joint sign
description and one-dimensional residual tag through the I1113 cuts. -/

namespace PaperI.CorridorBands

open Set MeasureTheory FirstOrder Filter
open PaperI.BoundedCharacteristic
open scoped Topology
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {α : Type*} (S : Set (α → ℝ)) := (univ : Set ℝ).Definable Language.ring S

theorem jointPlanarPiece_definable_for_certificate
    {α : Type} [Fintype α] {S : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)} (hS : RD S)
    {F : SlotProfile α S} {D : Set ((α ⊕ Fin 3) → ℝ)} {R : SelectedBaseData α F D} {N J : ℕ}
    (i : SelectedCellIndex R N J) : RD (jointPlanarPiece i) := by
  let e : ((α ⊕ Unit) ⊕ Unit) → (((α ⊕ Fin 7) ⊕ Unit) ⊕ Unit) :=
    Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr)) Sum.inr
  have h := (hS.preimage_comp e).inter ((selectedBaseJoint_definable i).preimage_comp Sum.inl)
  convert h using 1
  ext v
  have he : v ∘ e = Sum.elim (Sum.elim (fun a => v (Sum.inl (Sum.inl (Sum.inl a))))
      (fun _ : Unit => v (Sum.inl (Sum.inr ())))) (fun _ => v (Sum.inr ())) := by
    funext x
    rcases x with (a | u) | u
    · rfl
    · cases u
      rfl
    · cases u
      rfl
  simp only [jointPlanarPiece,mem_setOf_eq,mem_inter_iff,mem_preimage,he]

def CertificateCellShape (C E : Set Plane) (d : Plane → ℝ)
    (wstar c CP τ T U : ℝ) : Prop :=
  C = ∅ ∨ (∃ p, C = {p}) ∨
  (∃ z l r : ℝ, l < r ∧ C = horizontalArc z l r ∧ Nonempty (ActualBandArc C E d)) ∨
  (∃ a b : ℝ, ∃ Γ : ℝ → ℝ, ∃ k : ResidualIndex,
    a < b ∧ C = graphArc a b Γ ∧ AnalyticOnNhd ℝ Γ (Ioo a b) ∧
    OneDerivativeSign Γ (Ioo a b) ∧ Nonempty (ActualBandArc C E d) ∧
    (∀ z ∈ Ioo a b, smallResidual (deriv Γ z-d (Γ z,z)) k)) ∨
  (∃ W : ActualBandedCorridor C E d wstar c CP τ T U,
    AnalyticOnNhd ℝ W.left (Ioo W.a W.b) ∧ AnalyticOnNhd ℝ W.right (Ioo W.a W.b))

private theorem graphCorridor_unique_sides {a b a' b' : ℝ} {l r l' r' : ℝ → ℝ}
    (hl : ∀ z ∈ Ioo a b, l z < r z)
    (hl' : ∀ z ∈ Ioo a' b', l' z < r' z)
    (heq : graphCorridor a b l r = graphCorridor a' b' l' r') :
    Ioo a b = Ioo a' b' ∧ EqOn l l' (Ioo a b) ∧ EqOn r r' (Ioo a b) := by
  have proj (a b : ℝ) (l r : ℝ → ℝ) (hh : ∀ z ∈ Ioo a b, l z < r z) :
      Prod.snd '' graphCorridor a b l r = Ioo a b := by
    ext z
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact hq.1
    · intro hz
      have h := hh z hz
      exact ⟨((l z+r z)/2,z),⟨hz,⟨by linarith,by linarith⟩⟩,rfl⟩
  have hZ : Ioo a b = Ioo a' b' := by rw [← proj a b l r hl, heq, proj a' b' l' r' hl']
  have hHoriz (z : ℝ) (hz : z ∈ Ioo a b) : Ioo (l z) (r z) = Ioo (l' z) (r' z) := by
    have hz' : z ∈ Ioo a' b' := hZ ▸ hz
    ext y
    have h : (y,z) ∈ graphCorridor a b l r ↔ (y,z) ∈ graphCorridor a' b' l' r' := by rw [heq]
    simpa only [graphCorridor,mem_setOf_eq,hz,hz',true_and] using h
  refine ⟨hZ,?_,?_⟩
  · intro z hz
    have hH := congrArg sInf (hHoriz z hz)
    simpa only [csInf_Ioo (hl z hz),csInf_Ioo (hl' z (hZ ▸ hz))] using hH
  · intro z hz
    have hH := congrArg sSup (hHoriz z hz)
    simpa only [csSup_Ioo (hl z hz),csSup_Ioo (hl' z (hZ ▸ hz))] using hH

theorem classify_certificate_cell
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
    CertificateCellShape (slotPiece (RankedFiberCell A n gap) p
      (selectCellBase (bandTokenCutoffs wstar c CP τ T) p i)) E (d p) wstar c CP τ T U := by
  let cts := bandTokenCutoffs (N := N) (J := J) wstar c CP τ T
  let B := selectCellBase cts p i
  let C := slotPiece (RankedFiberCell A n gap) p B
  change CertificateCellShape C E (d p) wstar c CP τ T U
  have hsub (S : Set ℝ) : slotPiece (RankedFiberCell A n gap) p S ⊆ planeFiber A p :=
    fun _ hq => rankedFiberCell_subset A n gap hq.1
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
      CertificateCellShape C E (d p) wstar c CP τ T U := by
    have hh := slotPiece_of_singleton_base hCell hA gap F p z hz
    cases gap
    · exact Or.inr (Or.inl ⟨_, by simpa only [C,hB] using hh⟩)
    · obtain ⟨hlt,he⟩ := hh
      have hh : horizontalArc z (F.left p z) (F.right p z) ⊆ planeFiber A p := he ▸ hsub {z}
      have hArc := actualHorizontalArc (d := d p) hlt hh hAE
      have heq : C = horizontalArc z (F.left p z) (F.right p z) := by simpa only [C,hB] using he
      exact Or.inr (Or.inr (Or.inl ⟨z,_,_,hlt,heq,heq.symm ▸ hArc⟩))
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
          have hEq : C = graphArc a z (F.left p) := by simpa only [C,hB] using hshape
          have hs : EqOn (F.left p) (F.right p) (Ioo a z) := by
            intro x hx
            exact (rankedFiberCell_endpoint_value_shape
              (published_scalar_fiber_frontier_finite hCell A hA (Sum.elim p (fun _ => x)))
              ((F.domain p x).mp (hB' hx))).1
          have hm : EqOn (corridorMid (F.left p) (F.right p)) (F.left p) (Ioo a z) := by
            intro t ht
            unfold corridorMid
            rw [← hs ht]
            ring
          have hBand' (t : ℝ) (ht : t ∈ Ioo a z) :
              widthResidual wstar c CP τ T 0 (deriv (F.left p) t-d p (F.left p t,t)) (bandTokenIndex b) := by
            have he : corridorWidth (F.left p) (F.right p) t = 0 := by
              simp [corridorWidth,← hs ht]
            have hr := (hm.iteratedDeriv_of_isOpen isOpen_Ioo 1) ht
            rw [iteratedDeriv_one,iteratedDeriv_one] at hr
            simpa only [he,corridorResidual,hr,hm ht] using hBand t ht
          have hArc := actualGraphArc (f := F.left p) haz hleft (hsign 0)
            (fun t ht => (hbnd t ht).1) (hshape ▸ hsub (Ioo a z)) hAE hc
          have hi : ∃ r, ∀ t ∈ Ioo a z, smallResidual (deriv (F.left p) t-d p (F.left p t,t)) r := by
            generalize hb : bandTokenIndex b = r at hBand'
            cases r with
            | small r => exact ⟨r,fun t ht => (hBand' t ht).2⟩
            | large =>
              obtain ⟨t,ht⟩ := nonempty_Ioo.mpr haz
              exact (not_lt_of_ge hstar (hBand' t ht).1).elim
          obtain ⟨r,hr⟩ := hi
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a,z,F.left p,r,haz,hEq,hleft,hsign 0,hEq.symm ▸ hArc,hr⟩)))
        · obtain ⟨hlt,he⟩ := hshape
          have hEq : C = graphCorridor a z (F.left p) (F.right p) := by simpa only [C,hB] using he
          obtain ⟨W⟩ := actualOpenCorridor (l := F.left p) (r := F.right p)
            haz hT hU hstar (he ▸ hsub (Ioo a z)) hAE hc hd hu
            hleft hright (hsign 0) (hsign 1) (hsign 2) (hsign 3) hlt hbnd hpr (bandTokenIndex b) hBand
          obtain ⟨hI,hL,hR⟩ := graphCorridor_unique_sides hlt W.geometry.sides_lt W.represented
          have haL := AnalyticOnNhd.congr isOpen_Ioo hleft hL
          have haR := AnalyticOnNhd.congr isOpen_Ioo hright hR
          rw [hI] at haL haR
          have hW : ∃ V : ActualBandedCorridor (graphCorridor a z (F.left p) (F.right p)) E (d p) wstar c CP τ T U,
              AnalyticOnNhd ℝ V.left (Ioo V.a V.b) ∧ AnalyticOnNhd ℝ V.right (Ioo V.a V.b) := ⟨W,haL,haR⟩
          rw [← hEq] at hW
          exact Or.inr (Or.inr (Or.inr (Or.inr hW)))
  · left
    rw [not_nonempty_iff_eq_empty] at hnon
    simp only [C,slotPiece,hnon,preimage_empty,inter_empty]

end

end PaperI.CorridorBands
