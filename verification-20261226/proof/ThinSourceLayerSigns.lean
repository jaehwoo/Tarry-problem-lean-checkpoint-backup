import ThinSourceLayer
import ThinSourceLevelDefs

/-! Definability of each fixed component label, including unused slots.
Only the already recorded compatible Hardt chart graph is used. -/
noncomputable section
namespace PaperI.ThinSource.Layers
open Set
open scoped Classical

variable {ρ κ : Type} [Finite ρ] [Finite κ] {A : Set ((ρ ⊕ κ) → ℝ)}
    {M : Fin 2 → Set ((ρ ⊕ κ) → ℝ)} (D : CompatibleProjectionHardtData A M)
    (i : Fin D.n) {n : ℕ} (code : ConnectedComponents (Base D.toProjectionHardtData i) → Fin (n+1))
    (hinj : Function.Injective code)

include hinj in
theorem tag_sem (hCell : PublishedSemialgebraicCellDecomposition)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hA : HasPolynomialSignDescription A) (k : Fin (n+1)) :
    ∃ T, HasPolynomialSignDescription T ∧ ∀ u ∈ D.piece i, ∀ g ∈ projectionFiber A u,
      tag D.toProjectionHardtData i code (u,g) = k ↔ Sum.elim u g ∈ T := by
  by_cases hc : ∃ c, code c = k
  · obtain ⟨c,rfl⟩ := hc
    refine ⟨hardtTransportSet D.toProjectionHardtData i
      (componentSet (Base D.toProjectionHardtData i) c),?_,?_⟩
    · obtain ⟨_,_,hComp⟩ := published_family_uniform_component_sign_format hCell hHardt hQE A hA
      obtain ⟨B,_,_,hB⟩ := hComp (D.basePoint i).val
      apply hQE.finite_sign_description
      apply hardtTransportSet_definable D
      rw [componentSet_eq_connectedComponentIn]
      exact ⟨B,hB _⟩
    · exact fun u hu g hg => tag_iff D.toProjectionHardtData i code hinj u hu g hg c
  · refine ⟨∅,⟨∅,polynomialSignDetermined_empty⟩,?_⟩
    intro u hu g hg
    rw [tag_on D.toProjectionHardtData i code (a:=(u,g)) ⟨hu,hg⟩]
    exact ⟨fun h => (hc ⟨_,h⟩).elim,fun h => h.elim⟩

#print axioms tag_sem
end PaperI.ThinSource.Layers

namespace PaperI.ThinSource
open Set Layers
open scoped Classical

theorem full_component_cover {ρ : Type} {B : Set ((ρ ⊕ Unit) → ℝ)}
    (E : JointComponentPartition B) (u : (ρ ⊕ Unit) → ℝ) (hu : u ∈ B) :
    ∃ j : Fin E.count, u ∈ E.part j := by
  have he : Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) = u := by
    funext a; cases a <;> rfl
  have hx : u ∘ Sum.inr ∈ projectionFiber B (u ∘ Sum.inl) := by
    change Sum.elim _ _ ∈ B; rw [he]; exact hu
  obtain ⟨j,hj⟩ := E.cover _ _ hx
  exact ⟨j,he ▸ (show Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) ∈ E.part j from hj)⟩

theorem full_component_subset {ρ : Type} {B : Set ((ρ ⊕ Unit) → ℝ)}
    (E : JointComponentPartition B) (j : Fin E.count) :
    E.part j ⊆ B := by
  intro u hu
  have he : Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) = u := by
    funext a; cases a <;> rfl
  have hx : u ∘ Sum.inr ∈ projectionFiber (E.part j) (u ∘ Sum.inl) := by
    change Sum.elim _ _ ∈ E.part j; rw [he]; exact hu
  exact he ▸ (show Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) ∈ B from E.subset _ _ hx)

theorem level_cells {ρ : Type} [Finite ρ]
    (hCell : PublishedSemialgebraicCellDecomposition)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity)
    (A : Set (((ρ ⊕ Unit) ⊕ Fin 6) → ℝ)) (hA : HasPolynomialSignDescription A) :
    Nonempty (LevelCells A) := by
  have hdom := published_real_projection_has_sign_description hQE
    (hasPolynomialSignDescription_definable hA)
  obtain ⟨D⟩ := hHardt.projection_trivialization A (fun _ => A) hA hdom
    (fun _ => hA) (fun _ => subset_rfl)
  let E := fun i : Fin D.n => Classical.choice
    (published_joint_component_partition hCell hHardt hQE (D.piece i) (D.piece_semialgebraic i))
  let J := Σ i : Fin D.n, Fin (E i).count
  let e := (Fintype.equivFin J).symm
  let Y := D.toProjectionHardtData
  letI : ∀ i : Fin Y.n, Finite (ConnectedComponents (Base Y i)) :=
    fun i => published_finite_connectedComponents hCell.toFiniteConnectedCover _ (Y.fiber_semialgebraic i)
  let K := Σ i : Fin Y.n, ConnectedComponents (Base Y i)
  letI : Fintype K := Fintype.ofFinite K
  let code := fun (i : Fin Y.n) (c : ConnectedComponents (Base Y i)) =>
    ((Fintype.equivFin K) ⟨i,c⟩).succ
  have hi (i : Fin Y.n) : Function.Injective (code i) := by
    intro u v huv
    exact sigma_mk_injective (i:=i) ((Fintype.equivFin K).injective (Fin.succ_injective _ huv))
  let b := fun j => (E (e j).1).part (e j).2
  have sub (j) : b j ⊆ Y.piece (e j).1 := full_component_subset _ _
  refine ⟨{
    m := Fintype.card J
    n := Fintype.card K+1
    band := b
    band_sem := fun j => (E (e j).1).semialgebraic (e j).2
    ord := fun j => scalar_band_ord (E (e j).1) (e j).2
    cover := ?_
    idx := fun j => tag Y (e j).1 (code (e j).1)
    continuous := ?_
    same := ?_
    idx_sem := ?_ }⟩
  · intro u hu
    obtain ⟨i,hi⟩ := Y.cover u hu
    obtain ⟨j,hj⟩ := full_component_cover (E i) u hi
    exact ⟨e.symm ⟨i,j⟩,by unfold b; rw [e.apply_symm_apply]; exact hj⟩
  · intro j
    exact (tag_continuous Y _ (code (e j).1)).mono (fun _ h => ⟨sub j h.1,h.2⟩)
  · intro j u hu
    exact tag_same Y (e j).1 _ (hi _) u (sub j hu)
  · intro j k
    obtain ⟨T,hT,ht⟩ := tag_sem D (e j).1 (code (e j).1) (hi _) hCell hHardt hQE hA k
    exact ⟨T,hT,fun u hu => ht u (sub j hu)⟩

#print axioms full_component_cover
#print axioms full_component_subset
#print axioms level_cells
end PaperI.ThinSource
