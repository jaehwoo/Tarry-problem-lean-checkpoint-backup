import PaperILean.JointSemialgebraicComponents

/-! Uniform level intervals and labels over a parameter family. Both
cardinalities belong to the family, before a parameter is fixed. -/
noncomputable section
namespace PaperI.ThinSource
open Set

structure LevelCells {ρ : Type} (A : Set (((ρ ⊕ Unit) ⊕ Fin 6) → ℝ)) where
  m : ℕ
  n : ℕ
  band : Fin m → Set ((ρ ⊕ Unit) → ℝ)
  band_sem : ∀ j, HasPolynomialSignDescription (band j)
  ord : ∀ j (p : ρ → ℝ), {z : ℝ | Sum.elim p (fun _ : Unit => z) ∈ band j}.OrdConnected
  cover : ∀ u ∈ projectionDomain A, ∃ j, u ∈ band j
  idx : Fin m → (((ρ ⊕ Unit) → ℝ) × (Fin 6 → ℝ)) → Fin n
  continuous : ∀ j, ContinuousOn (idx j) {a | a.1 ∈ band j ∧ Sum.elim a.1 a.2 ∈ A}
  same : ∀ j u (_ : u ∈ band j) g h (hg : g ∈ projectionFiber A u) (hh : h ∈ projectionFiber A u),
    idx j (u,g) = idx j (u,h) →
    ConnectedComponents.mk (⟨g,hg⟩ : projectionFiber A u) =
      ConnectedComponents.mk (⟨h,hh⟩ : projectionFiber A u)
  idx_sem : ∀ j k, ∃ T, HasPolynomialSignDescription T ∧
    ∀ u ∈ band j, ∀ g ∈ projectionFiber A u, idx j (u,g) = k ↔ Sum.elim u g ∈ T

theorem scalar_band_ord {ρ : Type} {B : Set ((ρ ⊕ Unit) → ℝ)}
    (E : JointComponentPartition B) (j : Fin E.count) (p : ρ → ℝ) :
    {z : ℝ | Sum.elim p (fun _ : Unit => z) ∈ E.part j}.OrdConnected := by
  have h : IsPreconnected (projectionFiber (E.part j) p) := by
    rcases (projectionFiber (E.part j) p).eq_empty_or_nonempty with h|⟨x,h⟩
    · rw [h]; exact isPreconnected_empty
    rw [E.component p j x h]
    exact isPreconnected_connectedComponentIn
  have he : {z : ℝ | Sum.elim p (fun _ : Unit => z) ∈ E.part j} =
      (fun f : Unit → ℝ => f ()) '' projectionFiber (E.part j) p := by
    ext z
    constructor
    · exact fun hz => ⟨fun _ => z,hz,rfl⟩
    · rintro ⟨f,hf,rfl⟩
      have he' : (fun _ : Unit => f ()) = f := by funext i; cases i; rfl
      change (fun _ : Unit => f ()) ∈ projectionFiber (E.part j) p
      rw [he']; exact hf
  rw [he]
  exact (h.image _ (continuous_apply ()).continuousOn).ordConnected

#print axioms LevelCells
#print axioms scalar_band_ord
end PaperI.ThinSource
