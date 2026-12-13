import GraphRelationStrata
import ScalarRelationExpansion

open Set BigOperators MvPolynomial

namespace PaperI.RegularScalarRelation
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- A joint single-valued graph supplies a nonzero specialized polynomial
relation at every parameter, with one measurable array of uniformly bounded
size. The graph may be partial or empty in an individual fibre. -/
theorem measurable_family_graph_coefficients {ρ ι : Type} [Fintype ρ] [Fintype ι]
    (hQE : PublishedRealSemialgebraicity) (S : ι → Set (ρ ⊕ (Unit ⊕ Unit) → ℝ))
    (hS : ∀ i, univ.Definable FirstOrder.Language.ring (S i))
    (hsingle : ∀ i x s t u, Sum.elim x (polynomialGraphCoordinates (fun _ : Unit => s) t) ∈ S i →
      Sum.elim x (polynomialGraphCoordinates (fun _ : Unit => s) u) ∈ S i → t = u) :
    ∃ d e : ℕ, ∃ B : Fin d → Fin e → (ρ → ℝ) → ℝ,
      (∀ j k, Measurable (B j k)) ∧ (∀ x, ∃ j k, B j k x ≠ 0) ∧
      ∀ i x s t, Sum.elim x (polynomialGraphCoordinates (fun _ : Unit => s) t) ∈ S i →
        ∑ j, (∑ k, B j k x * s^k.val) * t^j.val = 0 := by
  classical
  choose A₀ hA₀ using fun i => hQE.finite_sign_description (S i) (hS i)
  let A := Finset.univ.biUnion A₀
  have hA (i : ι) : PolynomialSignDetermined A (S i) :=
    polynomialSignDetermined_mono (hA₀ i) (Finset.subset_biUnion_of_mem A₀ (Finset.mem_univ i))
  obtain ⟨d,e,B,expand⟩ := bivariate_family_coefficient_table
    (fun K : Finset A => candidate K)
  let b (j : Fin d) (k : Fin e) (x : ρ → ℝ) := eval x (B (activeFactors A x) j k)
  refine ⟨d,e,b,?_,?_,?_⟩
  · intro j k W hW
    have eq : b j k ⁻¹' W = ⋃ K : Finset A,
        {x | activeFactors A x = K} ∩ (fun x => eval x (B K j k)) ⁻¹' W := by
      ext x
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_setOf_eq]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, rfl, h⟩ => h⟩
    rw [eq]
    exact MeasurableSet.iUnion fun K => (measurableSet_activeFactors A K).inter
      ((B K j k).continuous_eval.measurable hW)
  · intro x
    by_contra! h
    apply candidate_nonzero A x
    apply MvPolynomial.funext
    intro z
    let s := z (.inl ())
    let t := z (.inr ())
    have heq : z = polynomialGraphCoordinates (fun _ : Unit => s) t := by
      funext i
      rcases i with (_ | _) <;> rfl
    rw [specializePolynomialFiber_eval, heq, expand]
    simp only [map_zero]
    change (∑ j, (∑ k, b j k x * s^k.val) * t^j.val) = 0
    simp [h]
  · intro i x s t hst
    exact (expand (activeFactors A x) x s t).symm.trans (candidate_vanishes (hA i) (hsingle i) x s t hst)

#print axioms measurable_family_graph_coefficients

end PaperI.RegularScalarRelation
