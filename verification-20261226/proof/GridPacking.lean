import GridCount
import GridFrames
import WindowFrames

/-! I303–340. At the fixed scale 2, count the catalogue indices at each
original reference frame. Gridding the relative coordinates extends this
one bound to every scale, including the original center displacements. -/
noncomputable section
open scoped Classical Matrix Matrix.L2OpNorm
namespace PaperI.Incidence

variable {κ : Type} [Fintype κ]

def UnitPacking (c : κ → PhysicalSpace) (B : κ → PositiveFrame) (Λ : ℝ) : Prop :=
  ∀ i, ((Finset.univ.filter (fun j =>
    ‖(B i).val⁻¹ * (B j).val‖ ≤ 2 ∧ ‖((B i).val⁻¹ * (B j).val)⁻¹‖ ≤ 2 ∧
    physicalEuclideanNorm ((B i).val⁻¹ *ᵥ (c j - c i)) ≤ 2)).card : ℝ) ≤ Λ

def gridFactor : ℝ := 33^12

theorem gridFactor_pos : 0 < gridFactor := by
  unfold gridFactor
  positivity

theorem UnitPacking.extend {c : κ → PhysicalSpace} {B : κ → PositiveFrame}
    {Λ : ℝ} (hp : UnitPacking c B Λ) (hΛ : 0 ≤ Λ) :
    OriginalPacking c B (gridFactor * Λ) := by
  intro i M hM
  let s := Finset.univ.filter (fun j =>
    ‖(B i).val⁻¹ * (B j).val‖ ≤ M ∧ ‖((B i).val⁻¹ * (B j).val)⁻¹‖ ≤ M ∧
    physicalEuclideanNorm ((B i).val⁻¹ *ᵥ (c j - c i)) ≤ M)
  let f := fun j => Grid.coords (c i) (B i) (c j) (B j)
  refine grid_count s f hM hΛ ?_ ?_
  · intro j hj
    obtain ⟨_,ha,_,ht⟩ := Finset.mem_filter.mp hj
    exact Grid.coords_bound ha ht
  · intro j hj
    obtain ⟨_,_,hj',_⟩ := Finset.mem_filter.mp hj
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (hp j)
    intro k hk
    obtain ⟨hk,hd⟩ := Finset.mem_filter.mp hk
    obtain ⟨hmem,_,hk',_⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨hmem,Grid.close_pair hM hj' hk' hd⟩

#print axioms UnitPacking.extend
end PaperI.Incidence
