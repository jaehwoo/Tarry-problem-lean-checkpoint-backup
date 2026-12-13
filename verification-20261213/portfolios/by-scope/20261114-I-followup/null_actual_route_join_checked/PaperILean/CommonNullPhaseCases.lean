import PaperILean.CommonNullBorelRoutes
import PaperILean.CommonNullRouteLengths
import PaperILean.CommonNullRQWindow

/-! One original-index partition and the exact short-phase family, before
selection of an original anchor or geometric endpoint. -/

namespace PaperI.CommonNullAssignment

open Set FirstOrder MeasureTheory
open PaperI.BoundedCharacteristic PaperI.CorridorBands
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

theorem certified_height_interval_or_empty {C E : Set Plane} {d : Plane → ℝ} {ws c CP τ T U : ℝ}
    (hs : CertificateCellShape C E d ws c CP τ T U) :
    C=∅ ∨ ∃ a b, a≤b ∧ closure (ShortProjectionCaps.heights C)=Icc a b := by
  rcases hs with h | ⟨q,rfl⟩ | ⟨z,l,r,hlt,rfl,_⟩ | ⟨a,b,γ,k,hab,rfl,_,_,_,_⟩ | ⟨W,_,_⟩
  · exact Or.inl h
  · right
    exact ⟨q.2,q.2,le_rfl,by simp [ShortProjectionCaps.heights]⟩
  · right
    exact ⟨z,z,le_rfl,by rw [horizontal_arc_heights hlt,closure_singleton,Icc_self]⟩
  · right
    exact ⟨a,b,hab.le,by rw [graph_arc_heights,closure_Ioo hab.ne]⟩
  · right
    refine ⟨W.a,W.b,W.geometry.hab.le,?_⟩
    exact (congrArg (closure ∘ ShortProjectionCaps.heights) W.represented).trans
      ((congrArg closure (graph_corridor_heights W.geometry.sides_lt)).trans (closure_Ioo W.geometry.hab.ne))

theorem cap_family_actual_cell {α : Type} {G : ModerateCorridor.SideGraph α}
    {E : (α → ℝ) → Set Plane} {d : (α → ℝ) → Plane → ℝ}
    {ws c CP τ T U : ℝ}
    (hShape : ∀ p,CertificateCellShape (CorridorBands.planeFiber G p) (E p) (d p) ws c CP τ T U)
    (p : α → ℝ) :
    ShortProjectionCaps.planeFiber (actualShortFamily G τ) p =
      if ShortProjectionCaps.heightSpan (CorridorBands.planeFiber G p)<τ
      then CorridorBands.planeFiber G p else ∅ := by
  rcases certified_height_interval_or_empty (hShape p) with h | ⟨a,b,hab,hZ⟩
  · simp only [h,ite_self]
    apply Set.eq_empty_iff_forall_not_mem.mpr
    intro q hq
    have hq' : q∈ShortProjectionCaps.planeFiber (capOrderedCell G) p := hq.1
    rw [capOrderedCell_fiber,h] at hq'
    exact hq'
  · let Z := ShortProjectionCaps.heights (CorridorBands.planeFiber G p)
    have hsub : Z⊆Icc a b := by rw [← hZ]; exact subset_closure
    have hNon : Z.Nonempty := by
      have hn : (closure Z).Nonempty := hZ.symm ▸ ⟨a,⟨le_rfl,hab⟩⟩
      exact closure_nonempty_iff.mp hn
    have hLo : BddBelow Z := ⟨a,fun z hz => (hsub hz).1⟩
    have hHi : BddAbove Z := ⟨b,fun z hz => (hsub hz).2⟩
    have ha : sInf Z=a := by
      have hh : sInf Z∈Icc a b := hZ ▸ csInf_mem_closure hNon hLo
      have hmin : closure Z⊆Ici (sInf Z) :=
        closure_minimal (fun _ hz => csInf_le hLo hz) isClosed_Ici
      exact le_antisymm (hmin (hZ.symm ▸ (show a∈Icc a b from ⟨le_rfl,hab⟩))) hh.1
    have hb : sSup Z=b := by
      have hh : sSup Z∈Icc a b := hZ ▸ csSup_mem_closure hNon hHi
      have hmax : closure Z⊆Iic (sSup Z) :=
        closure_minimal (fun _ hz => le_csSup hHi hz) isClosed_Iic
      exact le_antisymm hh.2 (hmax (hZ.symm ▸ (show b∈Icc a b from ⟨hab,le_rfl⟩)))
    have hc : ShortProjectionCaps.heightSpan (CorridorBands.planeFiber G p) = b-a := by
      change sSup Z-sInf Z=b-a
      rw [ha,hb]
    rw [hc]
    exact actualShortFamily_fiber hZ hab

theorem original_short_family_scope {α : Type} {G A : ModerateCorridor.SideGraph α}
    {E : (α → ℝ) → Set Plane} {d : (α → ℝ) → Plane → ℝ}
    {ws c CP τ T U : ℝ}
    (hShape : ∀ p,CertificateCellShape (CorridorBands.planeFiber G p) (E p) (d p) ws c CP τ T U)
    (hSub : ∀ p,CorridorBands.planeFiber G p⊆CorridorBands.planeFiber A p)
    (p : projectionDomain (actualShortFamily G τ)) :
    let C := ShortProjectionCaps.planeFiber (actualShortFamily G τ) p.val
    C=CorridorBands.planeFiber G p.val ∧ C⊆CorridorBands.planeFiber A p.val ∧ IsConnected C ∧
      ShortProjectionCaps.heightSpan C<τ := by
  let C := ShortProjectionCaps.planeFiber (actualShortFamily G τ) p.val
  have hN : C.Nonempty := ShortProjectionCaps.planeFiber_nonempty p.property
  have hEq := cap_family_actual_cell hShape p.val
  have hShort : ShortProjectionCaps.heightSpan (CorridorBands.planeFiber G p.val)<τ := by
    by_contra hh
    rw [if_neg hh] at hEq
    exact (nonempty_iff_ne_empty.mp hN) hEq
  rw [if_pos hShort] at hEq
  refine ⟨hEq,hEq ▸ hSub p.val,?_,?_⟩
  · rw [hEq]
    exact certified_nonempty_connected (hShape p.val) (hEq ▸ hN)
  · rwa [hEq]

end

end PaperI.CommonNullAssignment
