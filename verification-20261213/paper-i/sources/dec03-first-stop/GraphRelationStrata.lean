import PaperILean.CylindricalFiniteGraphCover
import PaperILean.SignGraphPolynomialRelation

open Set BigOperators MvPolynomial

namespace PaperI.RegularScalarRelation

noncomputable section

/-- A specialization is identically zero on a closed parameter set, including at degrees
where several coefficients vanish together. -/
theorem isClosed_specialization_zero {ρ κ : Type} (Q : MvPolynomial (ρ ⊕ κ) ℝ) :
    IsClosed {x : ρ → ℝ | specializePolynomialFiber x Q = 0} := by
  have h : {x : ρ → ℝ | specializePolynomialFiber x Q = 0} =
      ⋂ w : κ → ℝ, {x | eval (Sum.elim x w) Q = 0} := by
    ext x
    simp only [mem_setOf_eq,mem_iInter]
    rw [MvPolynomial.funext_iff]
    simp [specializePolynomialFiber_eval]
  rw [h]
  apply isClosed_iInter
  intro w
  have hc : Continuous (fun x : ρ → ℝ => Sum.elim x w) := by
    apply continuous_pi
    rintro (i | i)
    · exact continuous_apply _
    · exact continuous_const
  exact isClosed_eq (Q.continuous_eval.comp hc) continuous_const

/-- Keep precisely the nonzero sign polynomials after specialization. -/
def activeFactors {ρ : Type} (A : Finset (MvPolynomial (ρ ⊕ (Unit ⊕ Unit)) ℝ))
    (x : ρ → ℝ) : Finset A := by
  classical
  exact Finset.univ.filter fun i => specializePolynomialFiber x i.val ≠ 0

theorem measurableSet_activeFactors {ρ : Type} [Fintype ρ]
    (A : Finset (MvPolynomial (ρ ⊕ (Unit ⊕ Unit)) ℝ)) (B : Finset A) :
    MeasurableSet {x | activeFactors A x = B} := by
  classical
  have h : {x | activeFactors A x = B} =
      ⋂ i : A, (if i ∈ B then {x | specializePolynomialFiber x i.val ≠ 0}
        else {x | specializePolynomialFiber x i.val = 0}) := by
    ext x
    simp only [mem_setOf_eq,mem_iInter]
    rw [Finset.ext_iff]
    apply forall_congr'
    intro i
    by_cases hi : i ∈ B <;> simp [activeFactors, hi]
  rw [h]
  apply MeasurableSet.iInter
  intro i
  split_ifs
  · exact (isClosed_specialization_zero i.val).measurableSet.compl
  · exact (isClosed_specialization_zero i.val).measurableSet

/-- The joint candidate on a fixed choice of surviving factors. -/
def candidate {ρ : Type} {A : Finset (MvPolynomial (ρ ⊕ (Unit ⊕ Unit)) ℝ)}
    (B : Finset A) : MvPolynomial (ρ ⊕ (Unit ⊕ Unit)) ℝ := ∏ i ∈ B, i.val

theorem candidate_nonzero {ρ : Type} (A : Finset (MvPolynomial (ρ ⊕ (Unit ⊕ Unit)) ℝ))
    (x : ρ → ℝ) : specializePolynomialFiber x (candidate (activeFactors A x)) ≠ 0 := by
  classical
  unfold candidate specializePolynomialFiber
  rw [map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  exact (Finset.mem_filter.mp hi).2

theorem candidate_vanishes {ρ : Type} {A : Finset (MvPolynomial (ρ ⊕ (Unit ⊕ Unit)) ℝ)}
    {S : Set (ρ ⊕ (Unit ⊕ Unit) → ℝ)} (hS : PolynomialSignDetermined A S)
    (hsingle : ∀ x s t u, Sum.elim x (polynomialGraphCoordinates (fun _ : Unit => s) t) ∈ S →
      Sum.elim x (polynomialGraphCoordinates (fun _ : Unit => s) u) ∈ S → t = u)
    (x : ρ → ℝ) (s t : ℝ) (hst : Sum.elim x (polynomialGraphCoordinates (fun _ : Unit => s) t) ∈ S) :
    eval (Sum.elim x (polynomialGraphCoordinates (fun _ : Unit => s) t))
      (candidate (activeFactors A x)) = 0 := by
  classical
  have hs := polynomialSignDetermined_projectionFiber x A S hS
  have hfun (z : Unit → ℝ) (t u : ℝ) (ht : polynomialGraphCoordinates z t ∈ projectionFiber S x)
      (hu : polynomialGraphCoordinates z u ∈ projectionFiber S x) : t = u := by
    have hz : z = fun _ => z () := funext fun i => by cases i; rfl
    rw [hz] at ht hu
    exact hsingle x (z ()) t u ht hu
  obtain ⟨p, hp, hp0, he⟩ := single_valued_sign_graph_has_zero hs hfun (fun _ => s) t hst
  simp only [specializePolynomialFamily, Finset.mem_image] at hp
  obtain ⟨q, hq, heq⟩ := hp
  subst p
  unfold candidate
  rw [map_prod]
  apply Finset.prod_eq_zero (i := (⟨q,hq⟩ : A))
  · simpa [activeFactors] using hp0
  · exact (specializePolynomialFiber_eval x q _).symm.trans he

#print axioms isClosed_specialization_zero
#print axioms measurableSet_activeFactors
#print axioms candidate_nonzero
#print axioms candidate_vanishes

end
end PaperI.RegularScalarRelation
