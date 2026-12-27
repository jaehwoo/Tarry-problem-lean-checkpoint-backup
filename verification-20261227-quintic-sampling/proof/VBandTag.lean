import VBandSum
import VChartCost
import VNetBox

/-! II1106–1152. A finite tag identifies any remaining choice within
the same displacement cell. Raw rates outside the active coordinates
do not occur in the code. -/
noncomputable section
open Finset PaperII.Quintic
namespace PaperII.VChart
variable {ι : Type} {C : ℝ}

/-- At a fixed row and displacement pair, only the finite choice of
sampling tags is charged. This also covers an empty set of sheets. -/
theorem tag_multiplicity {m : ℕ} (S : Finset ι) (k : ι → Row × ℕ × ℕ)
    (tag : ι → Fin m) (hm : (m:ℝ) ≤ C)
    (hu : ∀ i ∈ S, ∀ j ∈ S, k i = k j → tag i = tag j → i = j) :
    ∀ z : Row × ℕ × ℕ, ((S.filter fun i => k i = z).card : ℝ) ≤ C := by
  intro z
  let I := S.filter (fun i => k i = z)
  have hin : Set.InjOn tag (↑I) := by
    intro i hi j hj he
    have hi' : i ∈ S ∧ k i = z := mem_filter.mp hi
    have hj' : j ∈ S ∧ k j = z := mem_filter.mp hj
    exact hu i hi'.1 j hj'.1 (hi'.2.trans hj'.2.symm) he
  have h : I.card ≤ m := by
    rw [← card_image_of_injOn hin]
    simpa only [Fintype.card_fin] using card_le_univ (I.image tag)
  exact (Nat.cast_le.mpr h).trans hm

#print axioms tag_multiplicity

theorem sheet_multiplicity {n m e : ℕ} {Q : ℝ}
    (s : Fin n → DSheet) (tag : Fin n → Fin m) (hm : (m:ℝ) ≤ Q^e)
    (hu : ∀ i j,
      bandKey (s i).row ((s i).row.band (s i).u (s i).w) (max 1 (s i).w) =
      bandKey (s j).row ((s j).row.band (s j).u (s j).w) (max 1 (s j).w) →
      tag i = tag j → i = j) :
    ∀ z : Row × ℕ × ℕ, ((univ.filter fun i =>
      bandKey (s i).row ((s i).row.band (s i).u (s i).w) (max 1 (s i).w) = z).card : ℝ) ≤ Q^e :=
  tag_multiplicity univ
    (fun i => bandKey (s i).row ((s i).row.band (s i).u (s i).w) (max 1 (s i).w))
    tag hm (fun i _ j _ => hu i j)

#print axioms sheet_multiplicity
end PaperII.VChart
