import PaperILean.NullSliceShearJets
import PaperILean.NullSliceActualGraph

/-! Readout of actual Taylor rows for the wide ribbon, using its full
ordinary graph window and its fixed triangular shear. -/

noncomputable section
namespace PaperI.NullSlice

open MvPolynomial Matrix StrongAtlas
open StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity

abbrev GraphRows (w : Bool) (D : ℕ) := {r : SelectedRow w D // r.val.1 = 1}

def graphIndex {w : Bool} {D : ℕ} (r : GraphRows w D) : Fin 2 →₀ ℕ :=
  rowExponent r.val.val.2.1 r.val.val.2.2

theorem graphIndex_injective {w : Bool} {D : ℕ} : Function.Injective (@graphIndex w D) := by
  intro r s h
  have h₀ := congrArg (fun e : Fin 2 →₀ ℕ => e 0) h
  have h₁ := congrArg (fun e : Fin 2 →₀ ℕ => e 1) h
  simp only [graphIndex,(rowExponent_coordinates _ _).1] at h₀
  simp only [graphIndex,(rowExponent_coordinates _ _).2] at h₁
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext (r.property.trans s.property.symm) (Prod.ext h₀ h₁)

theorem graphIndex_bound {w : Bool} {D : ℕ} (r : GraphRows w D) :
    graphBound w D (graphIndex r 0) (graphIndex r 1) := by
  have h := r.val.property
  have hs := r.property
  simp only [selectedRow,hs,graphIndex,(rowExponent_coordinates _ _).1,
    (rowExponent_coordinates _ _).2] at h ⊢
  simpa using h

theorem graphBound_of_total {D i j : ℕ} (hD : 6≤D) (w : Bool) (h : i+j ≤ D-2) :
    graphBound w D i j := by
  cases w
  · simp [graphBound,indexBound]
    omega
  · simp [graphBound,indexBound]
    omega

theorem graphIndex_contains_total {w : Bool} {D : ℕ} (hD : 6≤D) (e : Fin 2 →₀ ℕ)
    (h : e 0+e 1 ≤ D-2) : e ∈ Set.range (@graphIndex w D) := by
  refine ⟨⟨⟨(1,e 0,e 1),Or.inr (Or.inr (Or.inl ⟨rfl,graphBound_of_total hD w h⟩))⟩,rfl⟩,
    rowExponent_expand e⟩

def restoreWideGraphRow {D : ℕ} (r : GraphRows false D) : Bool := decide (graphIndex r 0 ≤ 1)

theorem wide_restoredGraphRow_total {D : ℕ} (hD : 6≤D) (r : GraphRows false D)
    (h : restoreWideGraphRow r = true) : graphIndex r 0 + graphIndex r 1 ≤ D-2 := by
  have he : graphIndex r 0 ≤ 1 := of_decide_eq_true h
  have hb := graphIndex_bound r
  simp [graphBound,indexBound] at hb
  omega

def wideGraphRowMatrix {D : ℕ} (P : SeedPolynomial) : Matrix (GraphRows false D) (GraphRows false D) ℝ :=
  partialGraphRestoration graphIndex restoreWideGraphRow (-P)

theorem wideGraphRowMatrix_det {D : ℕ} (P : SeedPolynomial) :
    (wideGraphRowMatrix (D:=D) P).det = 1 :=
  partialGraphRestoration_det graphIndex graphIndex_injective restoreWideGraphRow (-P)

def graphTaylorReadout {w : Bool} {D : ℕ} (c : Tangent → ℝ) (r : GraphRows w D) :=
  spatialTaylorCoeff r.val.val.2.1 r.val.val.2.2 c

theorem actualGraphRowTaylor {D : ℕ} {w : Bool} (ψ : Tangent → Tangent)
    (Γ : CoefficientParameters D → ℝ) (F : FullCoefficients D) (r : GraphRows w D) :
    actualOutput D w ψ Γ F r.val = graphTaylorReadout (graphSection D Γ F ∘ ψ) r := by
  rw [actualOutput_apply,if_pos r.property]
  rfl

/-- The ordinary inverse shear restores exactly rows with horizontal
index at most one, leaving every other derivative in fixed curved
coordinates. Its domain and range contain every original ordinary
graph row once. -/
theorem wideGraphRowMatrix_actual {D : ℕ} (hD : 6≤D)
    (P : SeedPolynomial) (hP : coeff 0 P = 0) (c : Tangent → ℝ)
    (hc : ContDiffAt ℝ (2*D : ℕ) c 0) :
    wideGraphRowMatrix P *ᵥ graphTaylorReadout (w:=false) (D:=D) (c ∘ shearCoordinates P) =
      fun r => if restoreWideGraphRow r then graphTaylorReadout c r
      else graphTaylorReadout (c ∘ shearCoordinates P) r := by
  let ψ := shearCoordinates P
  let f := c ∘ ψ
  let Q := tangentTaylorPolynomial (2*D) f
  have hf : ContDiffAt ℝ (2*D : ℕ) f 0 := by
    have h : ContDiffAt ℝ (2*D : ℕ) c (ψ 0) := by
      change ContDiffAt ℝ (2*D : ℕ) c (shearCoordinates P 0)
      rwa [shearCoordinates_center P hP]
    exact h.comp 0 (shearCoordinates_contDiff P _).contDiffAt
  have hQ : (fun r => coeff (graphIndex r) Q) = graphTaylorReadout (w:=false) (D:=D) f := by
    funext r
    exact coeff_tangentTaylorPolynomial (2*D) f hf _ _ (selectedRow_tangent_order_le D hD false r.val)
  have hClosed (r : GraphRows false D) (hr : restoreWideGraphRow r = true)
      (e : Fin 2 →₀ ℕ) (he : coeff (graphIndex r) (shearGraph (-P) (monomial e 1)) ≠ 0) :
      e ∈ Set.range (@graphIndex false D) := by
    exact graphIndex_contains_total hD e
      ((shearGraph_entry_total (-P) (by simp [hP]) (graphIndex r) e he).trans
        (wide_restoredGraphRow_total hD r hr))
  change wideGraphRowMatrix P *ᵥ graphTaylorReadout (w:=false) (D:=D) f = _
  rw [← hQ]
  have hL := partialGraphRestoration_readout graphIndex graphIndex_injective restoreWideGraphRow (-P) hClosed Q
  rw [wideGraphRowMatrix,hL]
  funext r
  have hd := selectedRow_tangent_order_le D hD false r.val
  cases hb : restoreWideGraphRow r
  · simp [hb]
  · simpa [hb] using shearGraph_restored_jet P hP c (2*D) _ _ hc hd

end PaperI.NullSlice
