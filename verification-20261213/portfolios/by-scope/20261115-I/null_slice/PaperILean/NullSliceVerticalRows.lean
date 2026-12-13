import PaperILean.NullSliceLiteralRows

/-! The long-first vertical graph windows under inverse shear. The
polynomials in this file order the short variable first so the displaced
variable can use the common triangular kernel. -/

noncomputable section
namespace PaperI.NullSlice

open MvPolynomial Matrix StrongAtlas StrongAtlasFixedInjectivity

def verticalGraphIndex {w : Bool} {D : ℕ} (r : GraphRows w D) : Fin 2 →₀ ℕ :=
  rowExponent r.val.val.2.2 r.val.val.2.1

theorem verticalGraphIndex_injective {w : Bool} {D : ℕ} : Function.Injective (@verticalGraphIndex w D) := by
  intro r s h
  have h₀ := congrArg (fun e : Fin 2 →₀ ℕ => e 0) h
  have h₁ := congrArg (fun e : Fin 2 →₀ ℕ => e 1) h
  simp only [verticalGraphIndex,(rowExponent_coordinates _ _).1] at h₀
  simp only [verticalGraphIndex,(rowExponent_coordinates _ _).2] at h₁
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext (r.property.trans s.property.symm) (Prod.ext h₁ h₀)

theorem verticalGraphIndex_bound {w : Bool} {D : ℕ} (r : GraphRows w D) :
    graphBound w D (verticalGraphIndex r 1) (verticalGraphIndex r 0) := by
  simpa only [verticalGraphIndex,graphIndex,(rowExponent_coordinates _ _).1,
    (rowExponent_coordinates _ _).2] using graphIndex_bound r

theorem verticalGraphIndex_range {w : Bool} {D : ℕ} (e : Fin 2 →₀ ℕ)
    (he : graphBound w D (e 1) (e 0)) :
    e ∈ Set.range (@verticalGraphIndex w D) := by
  refine ⟨⟨⟨(1,e 1,e 0),Or.inr (Or.inr (Or.inl ⟨rfl,he⟩))⟩,rfl⟩,rowExponent_expand e⟩

def restoreVerticalLowerRow {w : Bool} {D : ℕ} (r : GraphRows w D) : Bool :=
  decide (verticalGraphIndex r 0 + verticalGraphIndex r 1 ≤ D-2)

theorem weightedNonlinearGraphRestoration {D : ℕ}
    (P : SeedPolynomial) (hP : ∀ e : Fin 1 →₀ ℕ, e 0 < 2 → coeff e P = 0)
    (Q : GraphPolynomial) :
    let A := partialGraphRestoration (@verticalGraphIndex true D) (fun _ => true) (-P)
    A.det = 1 ∧ A *ᵥ (fun r => coeff (verticalGraphIndex r) Q) =
      (fun r => coeff (verticalGraphIndex r) (shearGraph (-P) Q)) := by
  dsimp only
  refine ⟨partialGraphRestoration_det _ verticalGraphIndex_injective _ _,?_⟩
  rw [partialGraphRestoration_readout _ verticalGraphIndex_injective]
  · rfl
  · intro r _ e he
    apply verticalGraphIndex_range e
    have hR := verticalGraphIndex_bound r
    apply shearGraph_entry_weighted (-P) (fun n hn => by simp [hP n hn]) D
      (verticalGraphIndex r) e ?_ he
    exact hR

theorem verticalLowerGraphRestoration {w : Bool} {D : ℕ} (hD : 6≤D)
    (P : SeedPolynomial) (hP : coeff 0 P = 0) (Q : GraphPolynomial) :
    let A := partialGraphRestoration (@verticalGraphIndex w D) restoreVerticalLowerRow (-P)
    A.det = 1 ∧
      A *ᵥ (fun r => coeff (verticalGraphIndex r) Q) =
      (fun r => if restoreVerticalLowerRow r then coeff (verticalGraphIndex r) (shearGraph (-P) Q)
        else coeff (verticalGraphIndex r) Q) := by
  dsimp only
  refine ⟨partialGraphRestoration_det _ verticalGraphIndex_injective _ _,?_⟩
  apply partialGraphRestoration_readout _ verticalGraphIndex_injective
  intro r hr e he
  have hQ : verticalGraphIndex r 0 + verticalGraphIndex r 1 ≤ D-2 := of_decide_eq_true hr
  have hq := (shearGraph_entry_total (-P) (by simp [hP]) (verticalGraphIndex r) e he).trans hQ
  exact verticalGraphIndex_range e (graphBound_of_total hD w (by simpa only [add_comm] using hq))

end PaperI.NullSlice
