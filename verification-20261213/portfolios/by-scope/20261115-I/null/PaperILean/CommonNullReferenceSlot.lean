import PaperILean.CommonNullOriginalScalarRoster

/-! Extend the original full coefficient parameter by a single midpoint
value. The original phase and all other charts use the original coordinates. -/

namespace PaperI.CommonNullAssignment

open Set FirstOrder
open PaperI.BoundedCharacteristic PaperI.GoodStrips
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {σ : Type} (G : Set (σ → ℝ)) := (univ : Set ℝ).Definable Language.ring G

def nullReferenceIndex (k : ℕ) (σ : Type) : NullScalarParameters k (σ ⊕ Unit) :=
  Sum.inr (Sum.inr ())

def nullReferenceInclusion {k : ℕ} {σ : Type} : NullScalarParameters k σ → NullScalarParameters k (σ ⊕ Unit) :=
  Sum.map id Sum.inl

def nullReferenceParameters {k : ℕ} {σ : Type} (p : NullScalarParameters k σ → ℝ) (v : ℝ) :
    NullScalarParameters k (σ ⊕ Unit) → ℝ :=
  Sum.elim (p ∘ Sum.inl) (Sum.elim (p ∘ Sum.inr) (fun _ => v))

def nullReferenceRelation {k : ℕ} {σ β : Type} (G : Set ((NullScalarParameters k σ ⊕ β) → ℝ)) :
    Set ((NullScalarParameters k (σ ⊕ Unit) ⊕ β) → ℝ) :=
  {u | u ∘ Sum.map nullReferenceInclusion id ∈ G}

theorem nullReferenceRelation_definable {k : ℕ} {σ β : Type}
    {G : Set ((NullScalarParameters k σ ⊕ β) → ℝ)} (hG : RD G) : RD (nullReferenceRelation G) :=
  hG.preimage_comp _

@[simp] theorem nullReferenceParameters_original {k : ℕ} {σ : Type} (p : NullScalarParameters k σ → ℝ)
    (v : ℝ) : nullReferenceParameters p v ∘ nullReferenceInclusion = p := by
  funext i
  cases i <;> rfl

@[simp] theorem nullReferenceParameters_phase {k : ℕ} {σ : Type} (p : NullScalarParameters k σ → ℝ)
    (v : ℝ) : nullReferenceParameters p v ∘ Sum.inl = p ∘ Sum.inl := rfl

@[simp] theorem nullReferenceParameters_at_reference {k : ℕ} {σ : Type}
    (p : NullScalarParameters k σ → ℝ) (v : ℝ) :
    nullReferenceParameters p v (nullReferenceIndex k σ) = v := rfl

theorem nullReferenceRelation_eval {k : ℕ} {σ β : Type}
    (p : NullScalarParameters k σ → ℝ) (v : ℝ) (q : β → ℝ)
    (G : Set ((NullScalarParameters k σ ⊕ β) → ℝ)) :
    Sum.elim (nullReferenceParameters p v) q∈nullReferenceRelation G ↔ Sum.elim p q∈G := by
  have he : Sum.elim (nullReferenceParameters p v) q ∘ Sum.map nullReferenceInclusion id = Sum.elim p q := by
    funext i
    rcases i with (a | a) | a <;> rfl
  change (Sum.elim (nullReferenceParameters p v) q ∘ Sum.map nullReferenceInclusion id)∈G ↔ _
  rw [he]

theorem nullReferenceRelation_realize {k : ℕ} {σ : Type}
    {G : Set ((NullScalarParameters k σ ⊕ Fin 3) → ℝ)}
    {p : NullScalarParameters k σ → ℝ} {f : Plane → ℝ} {E : Set Plane}
    (hG : RealizesOn G p f E) (v : ℝ) :
    RealizesOn (nullReferenceRelation G) (nullReferenceParameters p v) f E := by
  intro q hq y
  exact (nullReferenceRelation_eval p v ![q.1,q.2,y] G).trans (hG q hq y)

theorem originalReferencedScalarRoster_realize {k : ℕ} {σ : Type}
    {G : Set ((NullScalarParameters k σ ⊕ Fin 3) → ℝ)}
    {p : NullScalarParameters k σ → ℝ} {c : Plane → ℝ} {E : Set Plane}
    (hE : IsOpen E) (hG : RealizesOn G p c E) (v : ℝ) :
    ∀ i, RealizesOn (nullScalarRosterGraph (nullReferenceRelation G) (nullReferenceIndex k σ) i)
      (nullReferenceParameters p v) (nullScalarRoster (p ∘ Sum.inl) c v i) E := by
  intro i
  simpa only [nullReferenceParameters_phase,nullReferenceParameters_at_reference] using
    nullScalarRosterGraph_realize hE (nullReferenceRelation_realize hG v) (nullReferenceIndex k σ) i

end

end PaperI.CommonNullAssignment
