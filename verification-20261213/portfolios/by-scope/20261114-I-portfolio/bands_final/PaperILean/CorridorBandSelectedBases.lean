import PaperILean.CorridorBandFiniteTokens

/-! Base sets of one vertical slot, jointly sliced by the actual signs and
dyadic band before the final ranked scalar decomposition. -/

namespace PaperI.CorridorBands

open Set FirstOrder Filter
open scoped Topology
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {α : Type*} (S : Set (α → ℝ)) := (univ : Set ℝ).Definable Language.ring S

def slotSignLocus {α : Type} [Fintype α]
    {S : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)} (F : SlotProfile α S) (sign : Fin 4 → Bool) :
    Set ((α ⊕ Unit) → ℝ) := F.regular ∩ {v | ∀ i, v ∈ derivativePolarity
      (asScalarGraph (slotScalarGraph S i)) (sign i)}

theorem slotSignLocus_definable {α : Type} [Fintype α]
    {S : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)} (hS : RD S)
    (F : SlotProfile α S) (sign : Fin 4 → Bool) : RD (slotSignLocus F sign) := by
  apply F.regular_def.inter
  exact realDefinable_finite_all fun i => derivativePolarity_definable
    (asScalarGraph_definable (slotScalarGraph_definable hS i)) (sign i)

theorem slotSignLocus_realize {α : Type} [Fintype α]
    {A : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)} (hCell : PublishedFiniteConnectedCover)
    (hA : HasPolynomialSignDescription A) {n : ℕ} {gap : Bool}
    (F : SlotProfile α (RankedFiberCell A n gap)) (p : α → ℝ) {z : ℝ}
    (hz : z ∈ scalarProjectionFiber F.regular p) (sign : Fin 4 → Bool) :
    z ∈ scalarProjectionFiber (slotSignLocus F sign) p ↔
      ∀ i, if sign i then 0 ≤ deriv (slotScalarFunction F p i) z else deriv (slotScalarFunction F p i) z < 0 := by
  change (_ ∧ ∀ i, Sum.elim p (fun _ => z) ∈ derivativePolarity _ _) ↔ _
  refine ⟨fun h i => ?_,fun h => ⟨hz,fun i => ?_⟩⟩
  · exact (derivativePolarity_realize _ p _ z (sign i) (slotScalarGraph_local hCell hA F p hz i)
      (slotScalarFunction_analytic F p i z hz).differentiableAt).mp (h.2 i)
  · exact (derivativePolarity_realize _ p _ z (sign i) (slotScalarGraph_local hCell hA F p hz i)
      (slotScalarFunction_analytic F p i z hz).differentiableAt).mpr (h i)

theorem slotSignLocus_partition {α : Type} [Fintype α]
    {A : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)} (hCell : PublishedFiniteConnectedCover)
    (hA : HasPolynomialSignDescription A) {n : ℕ} {gap : Bool}
    (F : SlotProfile α (RankedFiberCell A n gap)) (p : α → ℝ) {z : ℝ}
    (hz : z ∈ scalarProjectionFiber F.regular p) :
    ∃! s : Fin 4 → Bool, z ∈ scalarProjectionFiber (slotSignLocus F s) p := by
  classical
  let s (i : Fin 4) : Bool := decide (0 ≤ deriv (slotScalarFunction F p i) z)
  have hs : z ∈ scalarProjectionFiber (slotSignLocus F s) p := by
    apply (slotSignLocus_realize hCell hA F p hz s).mpr
    intro i
    by_cases hi : 0 ≤ deriv (slotScalarFunction F p i) z
    · simpa only [s,decide_eq_true hi,if_true] using hi
    · simpa only [s,decide_eq_false_iff_not.mpr hi,Bool.false_eq_true,if_false] using lt_of_not_ge hi
  refine ⟨s,hs,fun t ht => ?_⟩
  funext i
  have h := (slotSignLocus_realize hCell hA F p hz t).mp ht i
  cases he : t i
  · have hh : deriv (slotScalarFunction F p i) z < 0 := by simpa only [he,Bool.false_eq_true,if_false] using h
    exact (decide_eq_false_iff_not.mpr hh.not_le).symm
  · have hh : 0 ≤ deriv (slotScalarFunction F p i) z := by simpa only [he,if_true] using h
    exact (decide_eq_true hh).symm

def enlargeBase {α β : Type*} (S : Set ((α ⊕ Unit) → ℝ)) :
    Set (((α ⊕ β) ⊕ Unit) → ℝ) :=
  {v | Sum.elim (fun i => v (Sum.inl (Sum.inl i))) (fun _ => v (Sum.inr ())) ∈ S}

theorem enlargeBase_definable {α β : Type*} {S : Set ((α ⊕ Unit) → ℝ)}
    (hS : RD S) : RD (enlargeBase (β := β) S) :=
  rankedScalar_definable_at S hS (Sum.inl ∘ Sum.inl) (Sum.inr ())

def selectedBase {α : Type} [Fintype α]
    {S : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)} (F : SlotProfile α S)
    (D : Set ((α ⊕ Fin 3) → ℝ)) (s : Fin 4 → Bool) (g : CorridorGate) :
    Set (((α ⊕ Fin 7) ⊕ Unit) → ℝ) :=
  enlargeBase (slotSignLocus F s) ∩ gateLocus (slotScalarGraph S 3)
    (residualGraph (asScalarGraph (slotScalarGraph S 2)) D) g

theorem selectedBase_definable {α : Type} [Fintype α]
    {S : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)} (hS : RD S)
    {D : Set ((α ⊕ Fin 3) → ℝ)} (hD : RD D) (F : SlotProfile α S)
    (s : Fin 4 → Bool) (g : CorridorGate) : RD (selectedBase F D s g) :=
  (enlargeBase_definable (slotSignLocus_definable hS F s)).inter
    (gateLocus_definable (slotScalarGraph_definable hS 3)
      (residualGraph_definable (asScalarGraph_definable (slotScalarGraph_definable hS 2)) hD) g)

theorem selectedBase_realize {α : Type} [Fintype α]
    {A : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)} (hCell : PublishedFiniteConnectedCover)
    (hA : HasPolynomialSignDescription A) {n : ℕ} {gap : Bool}
    (F : SlotProfile α (RankedFiberCell A n gap)) (p : α → ℝ) {z : ℝ}
    {d : (α → ℝ) → (ℝ × ℝ) → ℝ} (s : Fin 4 → Bool) (g : CorridorGate) (c : Fin 7 → ℝ) :
    z ∈ scalarProjectionFiber (selectedBase F (fieldGraph d) s g) (Sum.elim p c) ↔
    z ∈ scalarProjectionFiber (slotSignLocus F s) p ∧
      gateContains g c (corridorWidth (F.left p) (F.right p) z)
        (corridorResidual (d p) (F.left p) (F.right p) z) := by
  change (z ∈ scalarProjectionFiber (slotSignLocus F s) p ∧
    Sum.elim (Sum.elim p c) (fun _ => z) ∈ _) ↔ _
  apply and_congr_right
  intro hz
  have hzR : z ∈ scalarProjectionFiber F.regular p := hz.1
  apply gateLocus_realize
  · exact fun x => slotScalarGraph_realize hCell hA F p (F.subset hzR) 3 x
  · intro x
    exact residualGraph_realize _ p (slotScalarFunction F p 2) z x
      (slotScalarGraph_local hCell hA F p hzR 2)
      (slotScalarFunction_analytic F p 2 z hzR).differentiableAt

theorem slotWidth_bound {α : Type} [Fintype α]
    {A : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)} (hCell : PublishedFiniteConnectedCover)
    (hA : HasPolynomialSignDescription A) {n : ℕ} {gap : Bool}
    (F : SlotProfile α (RankedFiberCell A n gap)) (p : α → ℝ) {z T : ℝ}
    (hz : z ∈ scalarProjectionFiber F.B p)
    (hV : scalarProjectionFiber A (Sum.elim p (fun _ => z)) ⊆ Icc (-T) T) :
    |F.left p z| ≤ T ∧ |F.right p z| ≤ T ∧ corridorWidth (F.left p) (F.right p) z ≤ T := by
  let pz := Sum.elim p (fun _ : Unit => z)
  let S := RankedFiberCell A n gap
  have hS : scalarProjectionFiber S pz ⊆ Icc (-T) T := by
    intro x hx
    apply hV
    cases gap <;> exact hx.1
  have hH := closure_minimal hS isClosed_Icc
  have hshape := rankedFiberCell_endpoint_value_shape
    (published_scalar_fiber_frontier_finite hCell A hA pz) ((F.domain p z).mp hz)
  have hab : F.left p z ∈ Icc (-T) T ∧ F.right p z ∈ Icc (-T) T := by
    cases gap
    · obtain ⟨he,hs⟩ := hshape
      have hl : F.left p z ∈ scalarProjectionFiber (RankedFiberCell A n false) pz := by
        rw [hs]
        exact mem_singleton _
      change F.left p z = F.right p z at he
      exact ⟨hS hl,he ▸ hS hl⟩
    · obtain ⟨hlt,he⟩ := hshape
      change F.left p z < F.right p z at hlt
      change scalarProjectionFiber S pz = Ioo (F.left p z) (F.right p z) at he
      rw [he,closure_Ioo hlt.ne] at hH
      exact ⟨hH ⟨le_rfl,hlt.le⟩,hH ⟨hlt.le,le_rfl⟩⟩
  exact ⟨abs_le.mpr hab.1,abs_le.mpr hab.2,by
    change (F.right p z - F.left p z)/2 ≤ T
    linarith [hab.1.1,hab.2.2]⟩

end

end PaperI.CorridorBands
