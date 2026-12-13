import PaperILean.CorridorBandRegularity
import PaperILean.CorridorBandCoframe
import PaperILean.CorridorDyadicIndices
import PaperILean.GraphDerivativeLoci

/-! Cutting the jointly definable base of each actual vertical slot. -/

namespace PaperI.CorridorBands

open Set FirstOrder Filter MeasureTheory
open scoped Topology
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {α : Type*} (S : Set (α → ℝ)) := (univ : Set ℝ).Definable Language.ring S

theorem scalarDomain_definable {α : Type*} [Finite α] {A : Set (α ⊕ Unit → ℝ)}
    (hA : RD A) : RD {p | (scalarProjectionFiber A p).Nonempty} := by
  convert realDefinable_exists hA using 1
  ext p
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨fun _ => y,hy⟩
  · rintro ⟨f,hf⟩
    refine ⟨f (),?_⟩
    have he : f = fun _ => f () := by funext t; cases t; rfl
    change Sum.elim p (fun _ => f ()) ∈ A
    rwa [← he]

def endpointPairBase {α : Type*} (L R : Set (α ⊕ Unit → ℝ)) : Set (α → ℝ) :=
  uniqueGraphDomain L ∩ uniqueGraphDomain R

def orderedGraphPair {α : Type*} (L R : Set (α ⊕ Unit → ℝ)) :
    Set ((α ⊕ Fin 2) → ℝ) :=
  {v | Sum.elim (v ∘ Sum.inl) (fun _ => v (Sum.inr 0)) ∈ L ∧
    Sum.elim (v ∘ Sum.inl) (fun _ => v (Sum.inr 1)) ∈ R}

theorem orderedGraphPair_definable {α : Type*} {L R : Set (α ⊕ Unit → ℝ)}
    (hL : RD L) (hR : RD R) : RD (orderedGraphPair L R) :=
  (rankedScalar_definable_at L hL Sum.inl (Sum.inr 0)).inter
    (rankedScalar_definable_at R hR Sum.inl (Sum.inr 1))

def endpointMeanDiffGraph {α : Type*} (L R : Set (α ⊕ Unit → ℝ)) (diff : Bool) :
    Set ((α ⊕ Unit) → ℝ) :=
  {v | ∃ q : Fin 2 → ℝ, Sum.elim (v ∘ Sum.inl) q ∈ orderedGraphPair L R ∧
    2 * v (Sum.inr ()) = q 1 + (if diff then -q 0 else q 0)}

theorem endpointMeanDiffGraph_definable {α : Type*} [Finite α]
    {L R : Set (α ⊕ Unit → ℝ)} (hL : RD L) (hR : RD R) (diff : Bool) :
    RD (endpointMeanDiffGraph L R diff) := by
  let β := (α ⊕ Unit) ⊕ Fin 2
  let e : α ⊕ Fin 2 → β := Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  let u : MvPolynomial β ℝ := MvPolynomial.X (Sum.inl (Sum.inr ()))
  let l : MvPolynomial β ℝ := MvPolynomial.X (Sum.inr 0)
  let r : MvPolynomial β ℝ := MvPolynomial.X (Sum.inr 1)
  have hP : RD {v : β → ℝ | Sum.elim (v ∘ Sum.inl ∘ Sum.inl) (v ∘ Sum.inr) ∈ orderedGraphPair L R} := by
    exact (orderedGraphPair_definable hL hR).preimage_comp e
  have hQ : RD {v : β → ℝ | 2 * v (Sum.inl (Sum.inr ())) = v (Sum.inr 1) +
      (if diff then -v (Sum.inr 0) else v (Sum.inr 0))} := by
    cases diff
    · convert realPolynomial_zero_definable (MvPolynomial.C 2*u-(r+l)) using 1
      ext v
      simp only [mem_setOf_eq,u,l,r,Bool.false_eq_true,if_false,map_mul,map_sub,map_add,
        MvPolynomial.eval_C,MvPolynomial.eval_X,sub_eq_zero]
    · convert realPolynomial_zero_definable (MvPolynomial.C 2*u-(r+(-l))) using 1
      ext v
      simp only [mem_setOf_eq,u,l,r,if_true,map_mul,map_sub,map_add,map_neg,
        MvPolynomial.eval_C,MvPolynomial.eval_X,sub_eq_zero]
  exact realDefinable_exists (hP.inter hQ)

theorem endpointMeanDiffGraph_realize {α : Type*} (L R : Set (α ⊕ Unit → ℝ))
    (p : α → ℝ) (diff : Bool) {l r : ℝ}
    (hL : ∀ x : ℝ, Sum.elim p (fun _ => x) ∈ L ↔ x = l)
    (hR : ∀ x : ℝ, Sum.elim p (fun _ => x) ∈ R ↔ x = r) (y : ℝ) :
    Sum.elim p (fun _ => y) ∈ endpointMeanDiffGraph L R diff ↔
      y = (r + (if diff then -l else l))/2 := by
  change (∃ q : Fin 2 → ℝ,
    (Sum.elim p (fun _ => q 0) ∈ L ∧ Sum.elim p (fun _ => q 1) ∈ R) ∧
      2*y = q 1 + (if diff then -q 0 else q 0)) ↔ _
  simp only [hL,hR]
  constructor
  · rintro ⟨q,⟨hl,hr⟩,hq⟩
    rw [hl,hr] at hq
    linarith
  · intro hy
    refine ⟨![l,r],⟨rfl,rfl⟩,?_⟩
    change 2*y = r + (if diff then -l else l)
    linarith

def asScalarGraph {α : Type*} (G : Set ((α ⊕ Unit) ⊕ Unit → ℝ)) :
    Set ((α ⊕ Fin 2) → ℝ) :=
  {v | Sum.elim (Sum.elim (v ∘ Sum.inl) (fun _ => v (Sum.inr 0)))
      (fun _ => v (Sum.inr 1)) ∈ G}

theorem asScalarGraph_definable {α : Type*}
    {G : Set ((α ⊕ Unit) ⊕ Unit → ℝ)} (hG : RD G) : RD (asScalarGraph G) := by
  let e : (α ⊕ Unit) ⊕ Unit → α ⊕ Fin 2 :=
    Sum.elim (Sum.elim Sum.inl (fun _ => Sum.inr 0)) (fun _ => Sum.inr 1)
  convert hG.preimage_comp e using 1
  ext v
  show _ ↔ (v ∘ e) ∈ G
  have h : v ∘ e = Sum.elim (Sum.elim (v ∘ Sum.inl) (fun _ => v (Sum.inr 0)))
      (fun _ => v (Sum.inr 1)) := by
    funext i
    rcases i with (i | i) | i <;> rfl
  rw [h]
  rfl

def derivativePolarity {α : Type*} (G : Set ((α ⊕ Fin 2) → ℝ)) (positive : Bool) :
    Set ((α ⊕ Unit) → ℝ) :=
  if positive then graphDerivativeLocus G (Ici 0) else graphNegativeDerivativeRelation G

theorem derivativePolarity_definable {α : Type*} [Finite α]
    {G : Set ((α ⊕ Fin 2) → ℝ)} (hG : RD G) (positive : Bool) :
    RD (derivativePolarity G positive) := by
  cases positive
  · exact graphNegativeDerivativeRelation_definable hG
  · apply graphDerivativeLocus_definable hG
    simpa only [mem_Ici,map_zero,MvPolynomial.eval_X] using
      realPolynomial_le_definable (0 : MvPolynomial Unit ℝ) (MvPolynomial.X ())

theorem derivativePolarity_realize {α : Type*} (G : Set ((α ⊕ Fin 2) → ℝ))
    (p : α → ℝ) (f : ℝ → ℝ) (z : ℝ) (positive : Bool)
    (hG : ∀ᶠ t in 𝓝 z, ∀ y : ℝ, Sum.elim p ![t,y] ∈ G ↔ y = f t)
    (hf : DifferentiableAt ℝ f z) :
    Sum.elim p (fun _ => z) ∈ derivativePolarity G positive ↔
      (if positive then 0 ≤ deriv f z else deriv f z < 0) := by
  have hr (S : Set ℝ) : Sum.elim p (fun _ => z) ∈ graphDerivativeLocus G S ↔ deriv f z ∈ S := by
    constructor
    · rintro ⟨m,hm,hm'⟩
      have he := ((graphDerivativeRelation_realize_iff_of_local_graph G p f z (m ()) hG).mp hm).deriv
      simpa only [he] using hm'
    · intro h
      exact ⟨fun _ => deriv f z,
        (graphDerivativeRelation_realize_iff_of_local_graph G p f z (deriv f z) hG).mpr hf.hasDerivAt,h⟩
  cases positive
  · exact hr (Iio 0)
  · exact hr (Ici 0)

/-- Ranked actual base slots carry a common finite index, their joint Borel
description, and an exact point or open-interval shape in every fiber. -/
theorem published_base_ranked_slots
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) {α : Type} [Finite α]
    (B : Set ((α ⊕ Unit) → ℝ)) (hB : RD B)
    (hb : ∀ p : α → ℝ, ∃ T, scalarProjectionFiber B p ⊆ Icc (-T) T) :
    ∃ (N : ℕ) (S : Fin N × Bool → Set ((α ⊕ Unit) → ℝ)),
      (∀ i, @MeasurableSet ((α ⊕ Unit) → ℝ) (borel _) (S i) ∧ S i ⊆ B) ∧
      (∀ p z, z ∈ scalarProjectionFiber B p ↔ ∃! i, z ∈ scalarProjectionFiber (S i) p) ∧
      ∀ p i, (scalarProjectionFiber (S i) p).Nonempty →
        if i.2 then ∃ a b : ℝ, a < b ∧ scalarProjectionFiber (S i) p = Ioo a b
        else ∃ z, scalarProjectionFiber (S i) p = {z} := by
  have hsign := hQE.finite_sign_description _ hB
  obtain ⟨N,hN,hP⟩ := published_ranked_vertical_fiber_partition hCell hHardt hQE B hsign hb
  refine ⟨N,fun i => RankedFiberCell B i.1.val i.2,?_,hP,?_⟩
  · intro i
    refine ⟨hasPolynomialSignDescription_borel (hN i),?_⟩
    intro p hp
    rcases i with ⟨i,b⟩
    cases b <;> exact hp.1
  · intro p i hi
    exact rankedFiberCell_actual_shape (published_scalar_fiber_frontier_finite hCell B hsign p) hi

end

end PaperI.CorridorBands
