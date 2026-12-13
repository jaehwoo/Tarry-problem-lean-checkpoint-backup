import PaperILean.OriginalUniformPlanarPackage
import PaperILean.BoundedPolynomialTuple
import Mathlib.Algebra.MvPolynomial.Equiv

/-! Exact universal polynomial fibers of one joint sign formula. The Boolean
predicate is fixed before phases and the coefficients vary continuously. -/
noncomputable section
namespace PaperI
open Set MvPolynomial

private theorem gauss_specializePolynomialFiber_eq_map {α β : Type*} (p : α → ℝ)
    (Q : MvPolynomial (α ⊕ β) ℝ) :
    specializePolynomialFiber p Q =
      MvPolynomial.map (MvPolynomial.eval p) (MvPolynomial.sumToIter ℝ β α
        (MvPolynomial.rename (Equiv.sumComm α β) Q)) := by
  let A : MvPolynomial (α ⊕ β) ℝ →+* MvPolynomial β ℝ :=
    MvPolynomial.eval₂Hom MvPolynomial.C (Sum.elim (fun i => MvPolynomial.C (p i)) MvPolynomial.X)
  let B : MvPolynomial (α ⊕ β) ℝ →+* MvPolynomial β ℝ :=
    (MvPolynomial.map (MvPolynomial.eval p)).comp ((MvPolynomial.sumToIter ℝ β α).comp
      (MvPolynomial.rename (R := ℝ) (Equiv.sumComm α β)).toRingHom)
  have E : A = B := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [A,B,MvPolynomial.sumToIter_C]
    · intro i
      rcases i with i | i
      · simp [A,B,MvPolynomial.sumToIter_Xr]
      · simp [A,B,MvPolynomial.sumToIter_Xl]
  exact congrArg (fun R : MvPolynomial (α ⊕ β) ℝ →+* MvPolynomial β ℝ => R Q) E

theorem gauss_specialization_coeff_continuous {α β : Type*}
    (Q : MvPolynomial (α ⊕ β) ℝ) (m : β →₀ ℕ) :
    Continuous (fun p : α → ℝ => (specializePolynomialFiber p Q).coeff m) := by
  let R := MvPolynomial.sumToIter ℝ β α (MvPolynomial.rename (Equiv.sumComm α β) Q)
  have H (p : α → ℝ) : (specializePolynomialFiber p Q).coeff m =
      MvPolynomial.eval p (R.coeff m) := by
    rw [gauss_specializePolynomialFiber_eq_map,MvPolynomial.coeff_map]
  simpa only [H] using MvPolynomial.continuous_eval (R.coeff m)

/-- This is the exact original chart domain, including empty fibers and
specializations that lower degree. The size and Boolean table do not depend
on the coefficient parameter. -/
theorem gauss_joint_planar_domain_fixed_boolean_format {α : Type*} (S : Set ((α ⊕ Fin 2) → ℝ))
    (hS : HasPolynomialSignDescription S) :
    ∃ s d : ℕ, ∃ b : (Fin s → Bool × Bool) → Bool,
      ∃ c : (α → ℝ) → (Fin s × (Fin 2 → Fin (d+1))) → ℝ,
        Continuous c ∧
        ∀ p, projectionFiber S p = projectionFiber (universalPolynomialBooleanSet (Fin 2) s d b) (c p) := by
  classical
  obtain ⟨A,hA⟩ := hS
  let d : ℕ := A.sup MvPolynomial.totalDegree
  obtain ⟨Q,hQ,hQsign⟩ := exists_bounded_polynomial_tuple_of_signDetermined A S A.card d le_rfl
    (fun _ hq => Finset.le_sup hq) hA
  obtain ⟨b,hb⟩ := polynomialSignDetermined_exists_boolean_table Q S hQsign
  let qs (p : α → ℝ) (i : Fin A.card) := specializePolynomialFiber p (Q i)
  let c (p : α → ℝ) := polynomialFamilyCoefficients d (qs p)
  refine ⟨A.card,d,b,c,?_ ,?_⟩
  · apply continuous_pi
    rintro ⟨i,m⟩
    exact gauss_specialization_coeff_continuous (Q i) (boxedExponent d m)
  · intro p
    have H := universalPolynomialBooleanSet_fiber A.card d (qs p)
      (fun i => (specializePolynomialFiber_totalDegree_le p (Q i)).trans (hQ i)) b
    change projectionFiber S p = {x | Sum.elim (polynomialFamilyCoefficients d (qs p)) x ∈
      universalPolynomialBooleanSet (Fin 2) A.card d b}
    rw [H,hb]
    ext x
    have hc : polynomialFamilySignCode Q (Sum.elim p x) = polynomialFamilySignCode (qs p) x := by
      funext i
      simp only [polynomialFamilySignCode,qs,specializePolynomialFiber_eval]
    change b (polynomialFamilySignCode Q (Sum.elim p x)) = true ↔
      b (polynomialFamilySignCode (qs p) x) = true
    rw [hc]

end PaperI
