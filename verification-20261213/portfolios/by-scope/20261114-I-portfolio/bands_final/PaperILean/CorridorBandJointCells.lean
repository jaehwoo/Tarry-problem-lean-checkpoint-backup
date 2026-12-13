import PaperILean.CorridorBandSelectedBases
import Mathlib.Order.Interval.Set.Infinite

/-! Exhaustive mutually disjoint joint locators, including every exceptional
height. The active index count uses two finite logarithmic ranges. -/

namespace PaperI.CorridorBands

open Set FirstOrder Filter
open scoped Topology
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {α : Type*} (S : Set (α → ℝ)) := (univ : Set ℝ).Definable Language.ring S

theorem rankedFiberCell_subset {α : Type*} (S : Set (α ⊕ Unit → ℝ)) (n : ℕ) (tag : Bool) :
    RankedFiberCell S n tag ⊆ S := by cases tag <;> exact fun _ h => h.1

structure SelectedBaseData (α : Type) [Fintype α]
    {S : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)} (F : SlotProfile α S)
    (D : Set ((α ⊕ Fin 3) → ℝ)) where
  exceptionalN : ℕ
  regularN : (Fin 4 → Bool) × CorridorGate → ℕ
  exceptionalSign : ∀ i : Fin exceptionalN, HasPolynomialSignDescription (RankedFiberCell (F.B \ F.regular) i.val false)
  exceptionalCover : ∀ p z, z ∈ scalarProjectionFiber (F.B \ F.regular) p ↔
    ∃! i : Fin exceptionalN, z ∈ scalarProjectionFiber (RankedFiberCell (F.B \ F.regular) i.val false) p
  exceptionalShape : ∀ p (i : Fin exceptionalN),
    (scalarProjectionFiber (RankedFiberCell (F.B \ F.regular) i.val false) p).Nonempty →
      ∃ z, scalarProjectionFiber (RankedFiberCell (F.B \ F.regular) i.val false) p = {z}
  regularSign : ∀ (s : Fin 4 → Bool) (g : CorridorGate) (i : Fin (regularN (s,g)) × Bool),
    HasPolynomialSignDescription (RankedFiberCell (selectedBase F D s g) i.1.val i.2)
  regularCover : ∀ (s : Fin 4 → Bool) (g : CorridorGate) p z,
    z ∈ scalarProjectionFiber (selectedBase F D s g) p ↔ ∃! i : Fin (regularN (s,g)) × Bool,
      z ∈ scalarProjectionFiber (RankedFiberCell (selectedBase F D s g) i.1.val i.2) p
  regularShape : ∀ (s : Fin 4 → Bool) (g : CorridorGate) p (i : Fin (regularN (s,g)) × Bool),
    (scalarProjectionFiber (RankedFiberCell (selectedBase F D s g) i.1.val i.2) p).Nonempty →
    if i.2 then ∃ a b : ℝ, a < b ∧
      scalarProjectionFiber (RankedFiberCell (selectedBase F D s g) i.1.val i.2) p = Ioo a b
    else ∃ z, scalarProjectionFiber (RankedFiberCell (selectedBase F D s g) i.1.val i.2) p = {z}

theorem published_selected_base_data (hCell : PublishedFiniteConnectedCover)
    (hHardt : PublishedSemialgebraicHardtTriviality) (hQE : PublishedRealSemialgebraicity)
    {α : Type} [Fintype α] {S : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)} (hS : RD S)
    {D : Set ((α ⊕ Fin 3) → ℝ)} (hD : RD D) (F : SlotProfile α S)
    (hB : ∀ p : α → ℝ, ∃ T, scalarProjectionFiber F.B p ⊆ Icc (-T) T) :
    Nonempty (SelectedBaseData α F D) := by
  classical
  let Bad := F.B \ F.regular
  have hBad : RD Bad := F.b_def.inter F.regular_def.compl
  have hBadSign := hQE.finite_sign_description _ hBad
  obtain ⟨NB,hNB,hCB⟩ := published_ranked_vertical_fiber_partition hCell hHardt hQE Bad
    hBadSign (fun p => by obtain ⟨T,hT⟩ := hB p; exact ⟨T,fun _ h => hT h.1⟩)
  have hreg (q : (Fin 4 → Bool) × CorridorGate) : ∃ N : ℕ,
      (∀ i : Fin N × Bool, HasPolynomialSignDescription (RankedFiberCell (selectedBase F D q.1 q.2) i.1.val i.2)) ∧
      ∀ p z, z ∈ scalarProjectionFiber (selectedBase F D q.1 q.2) p ↔ ∃! i : Fin N × Bool,
        z ∈ scalarProjectionFiber (RankedFiberCell (selectedBase F D q.1 q.2) i.1.val i.2) p := by
    have hd := selectedBase_definable hS hD F q.1 q.2
    apply published_ranked_vertical_fiber_partition hCell hHardt hQE _ (hQE.finite_sign_description _ hd)
    intro p
    obtain ⟨T,hT⟩ := hB (p ∘ Sum.inl)
    exact ⟨T,fun _ h => hT (F.subset h.1.1)⟩
  choose NR hNR hCR using hreg
  refine ⟨⟨NB,NR,fun i => hNB (i,false),?_,?_,fun s g => hNR (s,g),
    fun s g p z => hCR (s,g) p z,?_⟩⟩
  · intro p z
    constructor
    · intro hz
      obtain ⟨⟨i,b⟩,hi,hu⟩ := (hCB p z).mp hz
      have hb : b = false := by
        cases b
        · rfl
        · have hs := rankedFiberCell_actual_shape
            (published_scalar_fiber_frontier_finite hCell Bad hBadSign p) (n := i.val) (gap := true)
            ⟨z,hi⟩
          obtain ⟨a,b,hab,he⟩ := hs
          have hsub : Ioo a b ⊆ scalarProjectionFiber Bad p := by
            intro t ht
            have ht' : t ∈ scalarProjectionFiber (RankedFiberCell Bad i.val true) p := he.symm ▸ ht
            exact ht'.1
          exact ((Set.Ioo_infinite hab) ((F.exceptional p).subset hsub)).elim
      subst b
      refine ⟨i,hi,fun j hj => ?_⟩
      exact congrArg Prod.fst (hu (j,false) hj)
    · rintro ⟨i,hi,_⟩
      exact hi.1
  · intro p i hi
    exact rankedFiberCell_actual_shape (published_scalar_fiber_frontier_finite hCell Bad hBadSign p) hi
  · intro s g p i hi
    have hsel := hQE.finite_sign_description _ (selectedBase_definable hS hD F s g)
    exact rankedFiberCell_actual_shape (published_scalar_fiber_frontier_finite hCell _ hsel p) hi

abbrev SelectedCellIndex {α : Type} [Fintype α]
    {S : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)} {F : SlotProfile α S}
    {D : Set ((α ⊕ Fin 3) → ℝ)} (R : SelectedBaseData α F D) (N J : ℕ) :=
  Fin R.exceptionalN ⊕ ((s : Fin 4 → Bool) × (b : BandToken N J) × Fin (R.regularN (s,bandTokenGate b)) × Bool)

def selectCellBase {α : Type} [Fintype α]
    {S : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)} {F : SlotProfile α S}
    {D : Set ((α ⊕ Fin 3) → ℝ)} {R : SelectedBaseData α F D} {N J : ℕ}
    (c : BandToken N J → Fin 7 → ℝ) (p : α → ℝ) : SelectedCellIndex R N J → Set ℝ
  | .inl i => scalarProjectionFiber (RankedFiberCell (F.B \ F.regular) i.val false) p
  | .inr ⟨s,b,i,tag⟩ => scalarProjectionFiber
      (RankedFiberCell (selectedBase F D s (bandTokenGate b)) i.val tag) (Sum.elim p (c b))

theorem selectedCellIndex_card {α : Type} [Fintype α]
    {S : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)} {F : SlotProfile α S}
    {D : Set ((α ⊕ Fin 3) → ℝ)} (R : SelectedBaseData α F D) :
    ∃ K : ℕ, ∀ N J : ℕ, Fintype.card (SelectedCellIndex R N J) ≤ K*(N+1)*(J+1) := by
  classical
  let B := ∑ q : (Fin 4 → Bool) × CorridorGate, R.regularN q
  have hB (q : (Fin 4 → Bool) × CorridorGate) : R.regularN q ≤ B := by
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
  let C := Fintype.card (Fin 4 → Bool) * (B*2)
  refine ⟨R.exceptionalN + C*5,fun N J => ?_⟩
  have hcount : Fintype.card (SelectedCellIndex R N J) ≤ R.exceptionalN + C * Fintype.card (BandToken N J) := by
    simp only [SelectedCellIndex,Fintype.card_sum,Fintype.card_fin,Fintype.card_sigma,Fintype.card_prod,Fintype.card_bool]
    apply Nat.add_le_add_left
    have hineq (s : Fin 4 → Bool) :
        (∑ i : BandToken N J, R.regularN (s,bandTokenGate i) * 2) ≤ Fintype.card (BandToken N J)*(B*2) := by
      calc
        _ ≤ ∑ _ : BandToken N J, B*2 := Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (hB _))
        _ = _ := by simp
    calc
      _ ≤ ∑ _ : Fin 4 → Bool, Fintype.card (BandToken N J)*(B*2) :=
        Finset.sum_le_sum fun s _ => hineq s
      _ = _ := by simp [C]; ring
  apply hcount.trans
  have hNJ : 1 ≤ (N+1)*(J+1) := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_right _ (by omega))
  have hk := Nat.mul_le_mul_left C (bandToken_card_le (N := N) (J := J))
  calc
    _ ≤ R.exceptionalN * ((N+1)*(J+1)) + C * (5*(N+1)*(J+1)) :=
      Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega)) hk
    _ = _ := by ring

theorem selectedCellBase_partition {α : Type} [Fintype α]
    {A : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)} (hCell : PublishedFiniteConnectedCover)
    (hA : HasPolynomialSignDescription A) {n : ℕ} {gap : Bool}
    (F : SlotProfile α (RankedFiberCell A n gap)) {d : (α → ℝ) → (ℝ × ℝ) → ℝ}
    (R : SelectedBaseData α F (fieldGraph d)) (p : α → ℝ) {N J : ℕ}
    (c : BandToken N J → Fin 7 → ℝ) (z : ℝ)
    (hToken : z ∈ scalarProjectionFiber F.regular p → ∃! b : BandToken N J,
      gateContains (bandTokenGate b) (c b) (corridorWidth (F.left p) (F.right p) z)
        (corridorResidual (d p) (F.left p) (F.right p) z)) :
    z ∈ scalarProjectionFiber F.B p ↔ ∃! i : SelectedCellIndex R N J,
      z ∈ selectCellBase c p i := by
  have hreg (s : Fin 4 → Bool) (b : BandToken N J) :
      z ∈ scalarProjectionFiber (selectedBase F (fieldGraph d) s (bandTokenGate b))
        (Sum.elim p (c b)) ↔ z ∈ scalarProjectionFiber (slotSignLocus F s) p ∧
          gateContains (bandTokenGate b) (c b) (corridorWidth (F.left p) (F.right p) z)
            (corridorResidual (d p) (F.left p) (F.right p) z) :=
    selectedBase_realize hCell hA F p s _ _
  have hselected {s : Fin 4 → Bool} {b : BandToken N J} {j : Fin (R.regularN (s,bandTokenGate b))}
      {k : Bool} (h : z ∈ selectCellBase c p (Sum.inr ⟨s,b,j,k⟩)) :
      z ∈ scalarProjectionFiber (selectedBase F (fieldGraph d) s (bandTokenGate b))
        (Sum.elim p (c b)) := rankedFiberCell_subset _ _ k h
  have hsub (i : SelectedCellIndex R N J) (hi : z ∈ selectCellBase c p i) :
      z ∈ scalarProjectionFiber F.B p := by
    rcases i with i | ⟨s,b,j,k⟩
    · exact hi.1.1
    · exact F.subset ((hreg s b).mp (hselected hi)).1.1
  constructor
  · intro hz
    by_cases hr : z ∈ scalarProjectionFiber F.regular p
    · obtain ⟨s,hs,hsu⟩ := slotSignLocus_partition hCell hA F p hr
      obtain ⟨b,hb,hbu⟩ := hToken hr
      obtain ⟨⟨j,k⟩,hi,hiu⟩ := (R.regularCover s (bandTokenGate b) _ z).mp ((hreg s b).mpr ⟨hs,hb⟩)
      refine ⟨.inr ⟨s,b,j,k⟩,hi,?_⟩
      rintro (a | ⟨t,u,i,l⟩) ha
      · exact (ha.1.2 hr).elim
      · have hh := (hreg t u).mp (hselected ha)
        have et : t = s := hsu _ hh.1
        have eu : u = b := hbu _ hh.2
        subst t u
        have hj := hiu (i,l) ha
        change (i,l) = (j,k) at hj
        cases hj
        rfl
    · obtain ⟨i,hi,hiu⟩ := (R.exceptionalCover p z).mp ⟨hz,hr⟩
      refine ⟨.inl i,hi,?_⟩
      rintro (j | ⟨s,b,j,k⟩) hj
      · exact congrArg Sum.inl (hiu j hj)
      · exact (hr ((hreg s b).mp (hselected hj)).1.1).elim
  · rintro ⟨i,hi,_⟩
    exact hsub i hi

end

end PaperI.CorridorBands
