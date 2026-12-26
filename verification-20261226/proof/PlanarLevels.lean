import ThinSourceLayerSigns
import ThinGaussBands
import LevelPaths

/-! I906–927. The number of bands and the alphabet precede the physical
parameters. Tags are evaluated at the actual height of each frame. -/
noncomputable section
namespace PaperI.ThinSource
open Set FullParentCore FullParentCore.Planar

variable {ρ : Type} {A : Set (((ρ ⊕ Unit) ⊕ Fin 6) → ℝ)}


def onLevels (A : Set (((ρ ⊕ Unit) ⊕ Fin 6) → ℝ)) (p : ρ → ℝ) : Set Frame :=
  {g | g ∈ projectionFiber A (atHeight p (g 5))}

def LevelCells.horizontal (D : LevelCells A) (p : ρ → ℝ)
    (h : ∀ z, FiberUnique (projectionFiber A (atHeight p z))) :
    Horizontal (Fin D.m) (Fin D.n) where
  regular := onLevels A p
  band := fun j => {z | atHeight p z ∈ D.band j}
  convex := fun j => D.ord j p
  cover := fun g hg => D.cover _ ⟨g,hg⟩
  idx := fun j g => D.idx j (atHeight p (g 5),g)
  continuous := by
    intro j
    have hcont : Continuous (fun g : Frame => atHeight p (g 5)) := by
      apply continuous_pi
      rintro (i|i)
      · exact continuous_const
      · exact continuous_apply 5
    exact (D.continuous j).comp (hcont.prodMk continuous_id).continuousOn
      (fun g hg => ⟨hg.2,hg.1⟩)
  injective := by
    intro j g f hg hf hz he hi
    have h5 : g 5 = f 5 := congrArg Prod.snd he
    have h4 : g 4 = f 4 := congrArg Prod.fst he
    change f ∈ projectionFiber A (atHeight p (f 5)) at hf
    change D.idx j (atHeight p (g 5),g) = D.idx j (atHeight p (f 5),f) at hi
    rw [← h5] at hf hi
    have hcomp := D.same j _ hz g f hg hf hi
    exact congrArg Subtype.val (h (g 5) _ _ hcomp h4)

theorem uniform_horizontal [Finite ρ]
    (hCell : PublishedSemialgebraicCellDecomposition)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity)
    (hA : HasPolynomialSignDescription A)
    (h : ∀ (p : ρ → ℝ) z, FiberUnique (projectionFiber A (atHeight p z))) :
    ∃ m n : ℕ, ∃ L : (ρ → ℝ) → Horizontal (Fin m) (Fin n),
      (∀ p, (L p).regular = onLevels A p) ∧
      (∀ j, ∃ S, HasPolynomialSignDescription S ∧
        ∀ p z, z ∈ (L p).band j ↔ atHeight p z ∈ S) ∧
      ∀ j k, ∃ T, HasPolynomialSignDescription T ∧
        ∀ p g, g ∈ (L p).regular → g 5 ∈ (L p).band j →
        ((L p).idx j g = k ↔ Sum.elim (atHeight p (g 5)) g ∈ T) := by
  obtain ⟨D⟩ := level_cells hCell hHardt hQE A hA
  refine ⟨D.m,D.n,fun p => D.horizontal p (h p),fun _ => rfl,
    fun j => ⟨D.band j,D.band_sem j,fun _ _ => Iff.rfl⟩,?_⟩
  intro j k
  obtain ⟨T,hT,hu⟩ := D.idx_sem j k
  exact ⟨T,hT,fun p g hg hj => hu _ hj _ hg⟩

#print axioms onLevels
#print axioms LevelCells.horizontal
#print axioms uniform_horizontal
end PaperI.ThinSource
