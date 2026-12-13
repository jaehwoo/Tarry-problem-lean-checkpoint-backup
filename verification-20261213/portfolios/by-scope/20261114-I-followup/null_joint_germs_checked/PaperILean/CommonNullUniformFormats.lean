import PaperILean.CommonNullSlotGraphs

/-! The actual selected physical branch supplies finite scalar graphs
for seed coordinates, raw rates, and the ribbon chart. -/

namespace PaperI.CommonNullAssignment

open Set FirstOrder MvPolynomial
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ModerateCorridor PaperI.GoodStrips
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {σ : Type} (G : Set (σ → ℝ)) := (univ : Set ℝ).Definable Language.ring G

def embeddedSeedFieldGraph {σ : Type} (F : Set ((σ ⊕ Fin 3) → ℝ))
    (A B : Set ((σ ⊕ Fin 2) → ℝ)) : Set ((σ ⊕ Fin 2) → ℝ) :=
  {q | q ∘ Sum.elim Sum.inl (![Sum.inr 0,Sum.inr 0,Sum.inr 1] : Fin 3 → σ ⊕ Fin 2) ∈
      fieldCompositionGraph F (curveAsField A) (curveAsField B)}

theorem embeddedSeedFieldGraph_definable {σ : Type} [Finite σ] {F : Set ((σ ⊕ Fin 3) → ℝ)}
    {A B : Set ((σ ⊕ Fin 2) → ℝ)} (hF : RD F) (hA : RD A) (hB : RD B) :
    RD (embeddedSeedFieldGraph F A B) :=
  (fieldCompositionGraph_definable hF (curveAsField_definable hA) (curveAsField_definable hB)).preimage_comp _

theorem embeddedSeedFieldGraph_realize {σ : Type} {F : Set ((σ ⊕ Fin 3) → ℝ)} {A B : Set ((σ ⊕ Fin 2) → ℝ)}
    {p : σ → ℝ} {d : Plane → ℝ} {f g : ℝ → ℝ} {E : Set Plane} {a b : ℝ}
    (hF : RealizesOn F p d E)
    (hA : ∀ s∈Ioo a b,∀ y,Sum.elim p ![s,y]∈A ↔ y=f s)
    (hB : ∀ s∈Ioo a b,∀ y,Sum.elim p ![s,y]∈B ↔ y=g s)
    (hSeed : ∀ s∈Ioo a b,(f s,g s)∈E) :
    ∀ s∈Ioo a b,∀ y,Sum.elim p ![s,y]∈embeddedSeedFieldGraph F A B ↔ y=d (f s,g s) := by
  intro s hs y
  -- The second coordinate only binds a dummy input. Both curve factors use fst.
  let R := Ioo a b ×ˢ Ioo (s-1) (s+1)
  have ha : RealizesOn (curveAsField A) p (f ∘ Prod.fst) R := by
    intro q hq z
    have h (i : σ ⊕ Fin 2) : (Sum.elim p ![q.1,q.2,z] ∘
        Sum.elim Sum.inl (![Sum.inr 0,Sum.inr 2] : Fin 2 → σ ⊕ Fin 3)) i = Sum.elim p ![q.1,z] i := by
      rcases i with i | i
      · rfl
      · fin_cases i <;> rfl
    change _ ∘ _ ∈ A ↔ _
    rw [funext h]
    exact hA _ hq.1 z
  have hb : RealizesOn (curveAsField B) p (g ∘ Prod.fst) R := by
    intro q hq z
    have h (i : σ ⊕ Fin 2) : (Sum.elim p ![q.1,q.2,z] ∘
        Sum.elim Sum.inl (![Sum.inr 0,Sum.inr 2] : Fin 2 → σ ⊕ Fin 3)) i = Sum.elim p ![q.1,z] i := by
      rcases i with i | i
      · rfl
      · fin_cases i <;> rfl
    change _ ∘ _ ∈ B ↔ _
    rw [funext h]
    exact hB _ hq.1 z
  have h := fieldCompositionGraph_realize hF ha hb (fun q hq => hSeed q.1 hq.1)
    (s,s) ⟨hs,⟨by linarith,by linarith⟩⟩ y
  have he : Sum.elim p ![s,y] ∘ Sum.elim Sum.inl (![Sum.inr 0,Sum.inr 0,Sum.inr 1] : Fin 3 → σ ⊕ Fin 2) =
      Sum.elim p ![s,s,y] := by
    funext i
    rcases i with i | i
    · rfl
    · fin_cases i <;> rfl
  change Sum.elim p ![s,y] ∘ Sum.elim Sum.inl (![Sum.inr 0,Sum.inr 0,Sum.inr 1] : Fin 3 → σ ⊕ Fin 2)
      ∈ fieldCompositionGraph F (curveAsField A) (curveAsField B) ↔ _
  rw [he]
  exact h

def parameterCurveGraph (σ : Type) (p : MvPolynomial σ ℝ) : Set ((σ ⊕ Fin 2) → ℝ) :=
  {x | x (Sum.inr 1)=eval (x ∘ Sum.inl) p}

theorem parameterCurveGraph_definable {σ : Type} (p : MvPolynomial σ ℝ) : RD (parameterCurveGraph σ p) := by
  convert realPolynomial_zero_definable (X (Sum.inr 1)-rename Sum.inl p : MvPolynomial (σ ⊕ Fin 2) ℝ) using 1
  ext x
  simp [parameterCurveGraph,eval_rename,sub_eq_zero]

def longitudinalIdentityGraph (σ : Type) : Set ((σ ⊕ Fin 2) → ℝ) := {x | x (Sum.inr 1)=x (Sum.inr 0)}

theorem longitudinalIdentityGraph_definable {σ : Type} : RD (longitudinalIdentityGraph σ) := by
  convert realPolynomial_zero_definable (X (Sum.inr 1)-X (Sum.inr 0) : MvPolynomial (σ ⊕ Fin 2) ℝ) using 1
  ext x
  simp [longitudinalIdentityGraph,sub_eq_zero]

theorem parameterCurveGraph_realize {σ : Type} (u : MvPolynomial σ ℝ) (p : σ → ℝ) (s t : ℝ) :
    Sum.elim p ![s,t]∈parameterCurveGraph σ u ↔ t=eval p u := Iff.rfl

theorem longitudinalIdentityGraph_realize {σ : Type} (p : σ → ℝ) (s t : ℝ) :
    Sum.elim p ![s,t]∈longitudinalIdentityGraph σ ↔ t=s := Iff.rfl

end

end PaperI.CommonNullAssignment
