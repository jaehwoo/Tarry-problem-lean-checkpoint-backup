import PaperILean.CorridorBandJointCells
import PaperILean.CorridorBandPackingBounds

/-! Actual graph corridors, graphs, horizontal arcs and individual points. -/

namespace PaperI.CorridorBands

open Set FirstOrder MeasureTheory
open PaperI.BoundedCharacteristic
open scoped ENNReal
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

def planeFiber {α : Type*} (S : Set (((α ⊕ Unit) ⊕ Unit) → ℝ))
    (p : α → ℝ) : Set Plane :=
  {q | q.1 ∈ scalarProjectionFiber S (Sum.elim p (fun _ => q.2))}

def slotPiece {α : Type*} (S : Set (((α ⊕ Unit) ⊕ Unit) → ℝ))
    (p : α → ℝ) (B : Set ℝ) : Set Plane := planeFiber S p ∩ Prod.snd ⁻¹' B

private abbrev RD {α : Type*} (S : Set (α → ℝ)) := (univ : Set ℝ).Definable Language.ring S

def selectedBaseJoint {α : Type} [Fintype α]
    {S : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)} {F : SlotProfile α S}
    {D : Set ((α ⊕ Fin 3) → ℝ)} {R : SelectedBaseData α F D} {N J : ℕ}
    (i : SelectedCellIndex R N J) : Set (((α ⊕ Fin 7) ⊕ Unit) → ℝ) :=
  match i with
  | .inl j => enlargeBase (RankedFiberCell (F.B \ F.regular) j.val false)
  | .inr ⟨s,b,j,k⟩ => RankedFiberCell (selectedBase F D s (bandTokenGate b)) j.val k

theorem selectedBaseJoint_definable {α : Type} [Fintype α]
    {S : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)} {F : SlotProfile α S}
    {D : Set ((α ⊕ Fin 3) → ℝ)} {R : SelectedBaseData α F D} {N J : ℕ}
    (i : SelectedCellIndex R N J) : RD (selectedBaseJoint i) := by
  rcases i with i | ⟨s,b,j,k⟩
  · exact enlargeBase_definable (hasPolynomialSignDescription_definable (R.exceptionalSign i))
  · exact hasPolynomialSignDescription_definable (R.regularSign s (bandTokenGate b) (j,k))

def jointPlanarPiece {α : Type} [Fintype α]
    {S : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)} {F : SlotProfile α S}
    {D : Set ((α ⊕ Fin 3) → ℝ)} {R : SelectedBaseData α F D} {N J : ℕ}
    (i : SelectedCellIndex R N J) : Set ((((α ⊕ Fin 7) ⊕ Unit) ⊕ Unit) → ℝ) :=
  {v | Sum.elim (Sum.elim (fun a => v (Sum.inl (Sum.inl (Sum.inl a))))
      (fun _ : Unit => v (Sum.inl (Sum.inr ())))) (fun _ => v (Sum.inr ())) ∈ S ∧
    (v ∘ Sum.inl) ∈ selectedBaseJoint i}

theorem jointPlanarPiece_borel (hQE : PublishedRealSemialgebraicity)
    {α : Type} [Fintype α] {S : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)} (hS : RD S) {F : SlotProfile α S}
    {D : Set ((α ⊕ Fin 3) → ℝ)} {R : SelectedBaseData α F D} {N J : ℕ}
    (i : SelectedCellIndex R N J) :
    @MeasurableSet ((((α ⊕ Fin 7) ⊕ Unit) ⊕ Unit) → ℝ) (borel _) (jointPlanarPiece i) := by
  apply hasPolynomialSignDescription_borel (hQE.finite_sign_description _ ?_)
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

theorem jointPlanarPiece_realize {α : Type} [Fintype α]
    {S : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)} {F : SlotProfile α S}
    {D : Set ((α ⊕ Fin 3) → ℝ)} {R : SelectedBaseData α F D} {N J : ℕ}
    (c : BandToken N J → Fin 7 → ℝ) (p : α → ℝ) (i : SelectedCellIndex R N J) :
    slotPiece S p (selectCellBase c p i) = planeFiber (jointPlanarPiece i)
      (Sum.elim p (match i with | .inl _ => (fun _ => 0) | .inr ⟨_,b,_,_⟩ => c b)) := by
  ext q
  rcases i with i | ⟨s,b,j,k⟩ <;> rfl

theorem planeFiber_ranked_partition {α : Type} [Fintype α]
    {A : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)} {V : ℕ}
    (hA : ∀ p y, y ∈ scalarProjectionFiber A p ↔ ∃! i : Fin V × Bool,
      y ∈ scalarProjectionFiber (RankedFiberCell A i.1.val i.2) p)
    (F : (i : Fin V × Bool) → SlotProfile α (RankedFiberCell A i.1.val i.2))
    {I : Fin V × Bool → Type} (B : ∀ i, I i → Set ℝ) (p : α → ℝ)
    (hB : ∀ i z, z ∈ scalarProjectionFiber (F i).B p ↔ ∃! j, z ∈ B i j) (q : Plane) :
    q ∈ planeFiber A p ↔ ∃! j : (i : Fin V × Bool) × I i,
      q ∈ slotPiece (RankedFiberCell A j.1.1.val j.1.2) p (B j.1 j.2) := by
  constructor
  · intro h
    obtain ⟨i,hi,hiu⟩ := (hA _ _).mp h
    have hz := ((F i).domain p q.2).mpr ⟨q.1,hi⟩
    obtain ⟨j,hj,hju⟩ := (hB i q.2).mp hz
    refine ⟨⟨i,j⟩,⟨hi,hj⟩,?_⟩
    rintro ⟨k,l⟩ ⟨h₁,h₂⟩
    have hk := hiu k h₁
    subst k
    exact congrArg (Sigma.mk i) (hju l h₂)
  · rintro ⟨⟨i,j⟩,h,_⟩
    exact rankedFiberCell_subset A i.1.val i.2 h.1

def graphArc (a b : ℝ) (f : ℝ → ℝ) : Set Plane :=
  {q | q.2 ∈ Ioo a b ∧ q.1 = f q.2}

def horizontalArc (z l r : ℝ) : Set Plane :=
  {q | q.2 = z ∧ q.1 ∈ Ioo l r}

theorem slotPiece_of_singleton_base {α : Type} [Fintype α]
    {A : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)} (hCell : PublishedFiniteConnectedCover)
    (hA : HasPolynomialSignDescription A) {n : ℕ} (gap : Bool)
    (F : SlotProfile α (RankedFiberCell A n gap)) (p : α → ℝ) (z : ℝ)
    (hz : z ∈ scalarProjectionFiber F.B p) :
    if gap then F.left p z < F.right p z ∧
      slotPiece (RankedFiberCell A n gap) p {z} = horizontalArc z (F.left p z) (F.right p z)
    else slotPiece (RankedFiberCell A n gap) p {z} = {(F.left p z,z)} := by
  have hshape := rankedFiberCell_endpoint_value_shape
    (published_scalar_fiber_frontier_finite hCell A hA (Sum.elim p (fun _ => z))) ((F.domain p z).mp hz)
  cases gap
  · obtain ⟨_,he⟩ := hshape
    ext q
    rcases q with ⟨y,t⟩
    change (_ ∧ t = z) ↔ ((y,t) = (F.left p z,z))
    constructor
    · rintro ⟨h,rfl⟩
      change y ∈ scalarProjectionFiber (RankedFiberCell A n false) (Sum.elim p (fun _ => t)) at h
      rw [he] at h
      exact Prod.ext h rfl
    · rintro h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      constructor
      · change F.left p t ∈ scalarProjectionFiber (RankedFiberCell A n false) (Sum.elim p (fun _ => t))
        rw [he]
        exact mem_singleton _
      · rfl
  · obtain ⟨hlt,he⟩ := hshape
    refine ⟨hlt,?_⟩
    ext q
    rcases q with ⟨y,t⟩
    change (_ ∧ t = z) ↔ (t = z ∧ y ∈ Ioo (F.left p z) (F.right p z))
    constructor
    · rintro ⟨h,rfl⟩
      exact ⟨rfl,he ▸ h⟩
    · rintro ⟨rfl,h⟩
      constructor
      · change y ∈ scalarProjectionFiber (RankedFiberCell A n true) (Sum.elim p (fun _ => t))
        rwa [he]
      · rfl

theorem slotPiece_of_open_base {α : Type} [Fintype α]
    {A : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)} (hCell : PublishedFiniteConnectedCover)
    (hA : HasPolynomialSignDescription A) {n : ℕ} (gap : Bool)
    (F : SlotProfile α (RankedFiberCell A n gap)) (p : α → ℝ) {a b : ℝ}
    (hz : Ioo a b ⊆ scalarProjectionFiber F.B p) :
    if gap then (∀ z ∈ Ioo a b, F.left p z < F.right p z) ∧
      slotPiece (RankedFiberCell A n gap) p (Ioo a b) = graphCorridor a b (F.left p) (F.right p)
    else slotPiece (RankedFiberCell A n gap) p (Ioo a b) = graphArc a b (F.left p) := by
  have hshape (z : ℝ) (h : z ∈ Ioo a b) := rankedFiberCell_endpoint_value_shape
    (published_scalar_fiber_frontier_finite hCell A hA (Sum.elim p (fun _ => z))) ((F.domain p z).mp (hz h))
  cases gap
  · ext q
    change (_ ∧ q.2 ∈ Ioo a b) ↔ (q.2 ∈ Ioo a b ∧ q.1 = F.left p q.2)
    rw [and_comm]
    apply and_congr_right
    intro hq
    change q.1 ∈ scalarProjectionFiber (RankedFiberCell A n false) (Sum.elim p (fun _ => q.2)) ↔ _
    rw [(hshape _ hq).2]
    rfl
  · refine ⟨fun z h => (hshape _ h).1,?_⟩
    ext q
    change (_ ∧ q.2 ∈ Ioo a b) ↔ (q.2 ∈ Ioo a b ∧ q.1 ∈ Ioo (F.left p q.2) (F.right p q.2))
    rw [and_comm]
    apply and_congr_right
    intro hq
    change q.1 ∈ scalarProjectionFiber (RankedFiberCell A n true) (Sum.elim p (fun _ => q.2)) ↔ _
    rw [(hshape _ hq).2]
    rfl

end

end PaperI.CorridorBands
