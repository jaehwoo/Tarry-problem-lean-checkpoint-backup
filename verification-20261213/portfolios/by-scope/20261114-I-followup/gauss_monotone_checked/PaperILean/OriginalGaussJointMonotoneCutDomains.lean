import PaperILean.OriginalGaussFiniteCutCatalogue
import PaperILean.PublishedOpenMonotoneCuts
import PaperILean.JointVariableIntervalCuts

/-! A common ordered cut family of semialgebraic scalar graph fibers.
The cells are the open consecutive intervals and the genuine retained
points. Endpoints outside the graph domain are never added as roots. -/
noncomputable section
namespace PaperI
open Set FirstOrder
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

abbrev OriginalGaussMonotoneInput (α : Type) := α ⊕ Fin 2

def originalGaussMonotoneCuts {α : Type} (G : Set ((α ⊕ Fin 2) → ℝ)) :
    Set ((OriginalGaussMonotoneInput α ⊕ Unit) → ℝ) :=
  graphMonotonicityBadRelation G ∪
    {v | v (Sum.inr ()) = v (Sum.inl (Sum.inr 0))} ∪
    {v | v (Sum.inr ()) = v (Sum.inl (Sum.inr 1))}

theorem originalGaussMonotoneCuts_definable {α : Type} [Finite α]
    {G : Set ((α ⊕ Fin 2) → ℝ)} (hG : (univ : Set ℝ).Definable Language.ring G) :
    (univ : Set ℝ).Definable Language.ring (originalGaussMonotoneCuts G) := by
  have h0 := realPolynomial_zero_definable
    (MvPolynomial.X (Sum.inr () : MonotonicityBase α) - MvPolynomial.X (Sum.inl (Sum.inr 0)))
  have h1 := realPolynomial_zero_definable
    (MvPolynomial.X (Sum.inr () : MonotonicityBase α) - MvPolynomial.X (Sum.inl (Sum.inr 1)))
  convert ((graphMonotonicityBadRelation_definable hG).union h0).union h1 using 1
  ext v
  simp [originalGaussMonotoneCuts, sub_eq_zero]

theorem published_originalGauss_finite_monotone_events {α : Type} [Finite α]
    (hCell : PublishedFiniteConnectedCover)
    (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hMono : PublishedOneVariableMonotonicity)
    {G : Set ((α ⊕ Fin 2) → ℝ)} (hG : (univ : Set ℝ).Definable Language.ring G) :
    ∃ K : ℕ, ∀ (p : α → ℝ) (f : ℝ → ℝ) (a b : ℝ),
      a ≤ b → ContinuousOn f (Ioo a b) →
      (∀ t ∈ Ioo a b, ∀ y : ℝ, Sum.elim p ![t,y] ∈ G ↔ y = f t) →
      let C := scalarProjectionFiber (originalGaussMonotoneCuts G) (Sum.elim p ![a,b])
      C.Finite ∧ Nat.card C ≤ K ∧ a ∈ C ∧ b ∈ C ∧ C ⊆ Icc a b ∧
        ∀ u ∈ C, ∀ v ∈ C, (∀ x ∈ Ioo u v, x ∉ C) →
          MonotoneOn f (Ioo u v) ∨ AntitoneOn f (Ioo u v) := by
  have hdef := originalGaussMonotoneCuts_definable hG
  have hs := hQE.finite_sign_description _ hdef
  obtain ⟨K,hK⟩ := published_scalar_finite_fiber_card_bound hCell hHardt hQE _ hs
  refine ⟨K,?_⟩
  intro p f a b hab hf hrep C
  have hGraph := published_openScalarGraph_sign_description_open hQE hG p f a b hrep
  have hfin := published_monotonicityBadSet_finite hMono f a b hGraph
  have he := scalar_bad_fiber_eq_monotonicityBadSet_open G p f a b hrep
  have ce : C = MonotonicityBadSet f a b ∪ {a} ∪ {b} := by
    ext x
    change ((x ∈ scalarProjectionFiber (graphMonotonicityBadRelation G) (Sum.elim p ![a,b]) ∨ x = a) ∨ x = b) ↔ _
    rw [he]
    rfl
  have hcf : C.Finite := ce.symm ▸ (hfin.union (finite_singleton a)).union (finite_singleton b)
  have hA : a ∈ C := by rw [ce]; exact Or.inl (Or.inr rfl)
  have hB : b ∈ C := by rw [ce]; exact Or.inr rfl
  have hsub : C ⊆ Icc a b := by
    rw [ce]
    intro x hx
    rcases hx with (hx | hx) | hx
    · exact ⟨hx.1.1.le,hx.1.2.le⟩
    · have : x = a := hx
      exact this.symm ▸ ⟨le_rfl,hab⟩
    · have : x = b := hx
      exact this.symm ▸ ⟨hab,le_rfl⟩
  refine ⟨hcf,hK _ hcf,hA,hB,hsub,?_⟩
  intro u hu v hv havoid
  apply monotoneOn_or_antitoneOn_of_no_bad_points_open hf (hsub hu).1 (hsub hv).2
  intro x hx hbad
  apply havoid x hx
  rw [ce]
  exact Or.inl (Or.inl hbad)

theorem originalGauss_monotone_arc_point_cases
    (C : Finset ℝ) {a b t : ℝ} (ha : a ∈ C) (hb : b ∈ C) (ht : t ∈ Ioo a b) :
    t ∈ C ∨ ∃ u ∈ C, ∃ v ∈ C, t ∈ Ioo u v ∧ (∀ x ∈ Ioo u v, x ∉ C) := by
  classical
  by_cases hc : t ∈ C
  · exact Or.inl hc
  · obtain ⟨u,hu,v,hv,huv,hvu,hgap⟩ := exists_consecutive_cuts_around_point C ha hb ht hc
    exact Or.inr ⟨u,hu,v,hv,⟨huv,hvu⟩,fun x hx hC => hgap x hC hx⟩

theorem originalGauss_graph_tag_monotone {a b u v : ℝ}
    (f : ℝ → ℝ) (hf : ContinuousOn f (Ioo a b))
    (hau : a ≤ u) (hvb : v ≤ b)
    (hbad : ∀ x ∈ Ioo u v, x ∉ MonotonicityBadSet f a b)
    (dir : Fin 2) :
    let γ : ℝ → OriginalGaussPlane := fun t => if dir=0 then ![t,f t] else ![f t,t]
    ContinuousOn γ (Ioo u v) ∧ (∀ x, γ x dir=x) ∧
      ∀ j, MonotoneOn (fun t => γ t j) (Ioo u v) ∨ AntitoneOn (fun t => γ t j) (Ioo u v) := by
  have hh := hf.mono (Ioo_subset_Ioo hau hvb)
  have hm := monotoneOn_or_antitoneOn_of_no_bad_points_open hf hau hvb hbad
  fin_cases dir
  · dsimp only
    refine ⟨?_,fun _ => rfl,?_⟩
    · apply continuousOn_pi.mpr
      intro j
      fin_cases j
      · exact continuous_id.continuousOn
      · exact hh
    · intro j
      fin_cases j
      · exact Or.inl fun _ _ _ _ h => h
      · exact hm
  · dsimp only
    refine ⟨?_,fun _ => rfl,?_⟩
    · apply continuousOn_pi.mpr
      intro j
      fin_cases j
      · exact hh
      · exact continuous_id.continuousOn
    · intro j
      fin_cases j
      · exact hm
      · exact Or.inl fun _ _ _ _ h => h

end PaperI
