import PaperILean.SignGraphPolynomialRelation
import Mathlib.Algebra.Polynomial.Eval.Degree

open MvPolynomial
open scoped BigOperators
noncomputable section
namespace PaperI.RegularScalarRelation

private def expand {ρ : Type} :
    MvPolynomial (ρ ⊕ (Unit ⊕ Unit)) ℝ →+* Polynomial (Polynomial (MvPolynomial ρ ℝ)) :=
  eval₂Hom (Polynomial.C.comp (Polynomial.C.comp MvPolynomial.C))
    (Sum.elim (fun i => Polynomial.C (Polynomial.C (X i)))
      (Sum.elim (fun _ => Polynomial.C Polynomial.X) (fun _ => Polynomial.X)))

private theorem eval_expand {ρ : Type} (Q : MvPolynomial (ρ ⊕ (Unit ⊕ Unit)) ℝ)
    (x : ρ → ℝ) (s t : ℝ) :
    eval (Sum.elim x (polynomialGraphCoordinates (fun _ : Unit => s) t)) Q =
      (expand Q).eval₂ (Polynomial.eval₂RingHom (eval x) s) t := by
  let V := Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (eval x) s) t
  have hcomp : eval (Sum.elim x (polynomialGraphCoordinates (fun _ : Unit => s) t)) =
      V.comp expand := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [expand, V]
    · rintro (i | j | l) <;> simp [expand, V, polynomialGraphCoordinates]
  exact RingHom.congr_fun hcomp Q

private theorem eval_table {ρ : Type} {d e : ℕ} (T : Polynomial (Polynomial (MvPolynomial ρ ℝ)))
    (x : ρ → ℝ) (s t : ℝ) (hd : T.natDegree < d)
    (he : ∀ j : Fin d, (T.coeff j.val).natDegree < e) :
    T.eval₂ (Polynomial.eval₂RingHom (eval x) s) t =
      ∑ j : Fin d, (∑ i : Fin e, eval x ((T.coeff j.val).coeff i.val) * s^i.val) * t^j.val := by
  rw [Polynomial.eval₂_eq_sum_range' _ hd, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  change (T.coeff j.val).eval₂ (eval x) s = _
  rw [Polynomial.eval₂_eq_sum_range' (eval x) (he j) s, ← Fin.sum_univ_eq_sum_range]

/-- One uniform coefficient table for a finite family, obtained before specializing x. -/
theorem bivariate_family_coefficient_table {ρ K : Type} [Fintype K]
    (Q : K → MvPolynomial (ρ ⊕ (Unit ⊕ Unit)) ℝ) :
    ∃ d e : ℕ, ∃ B : K → Fin d → Fin e → MvPolynomial ρ ℝ, ∀ l x s t,
      eval (Sum.elim x (polynomialGraphCoordinates (fun _ : Unit => s) t)) (Q l) =
        ∑ j : Fin d, (∑ i : Fin e, eval x (B l j i) * s^i.val) * t^j.val := by
  classical
  let T (l : K) := expand (Q l)
  obtain ⟨d₀, hd₀⟩ := (Set.finite_range (fun l : K => (T l).natDegree)).exists_le
  let d := d₀+1
  have hd (l : K) : (T l).natDegree < d := Nat.lt_succ_of_le (hd₀ _ ⟨l,rfl⟩)
  obtain ⟨e₀, he₀⟩ := (Set.finite_range (fun w : K × Fin d => ((T w.1).coeff w.2.val).natDegree)).exists_le
  have he (l : K) (j : Fin d) : ((T l).coeff j.val).natDegree < e₀+1 :=
    Nat.lt_succ_of_le (he₀ _ ⟨(l,j),rfl⟩)
  refine ⟨d,e₀+1,fun l j i => ((T l).coeff j.val).coeff i.val, ?_⟩
  intro l x s t
  exact (eval_expand (Q l) x s t).trans (eval_table (T l) x s t (hd l) (he l))

theorem bivariate_coefficient_table {ρ : Type} (Q : MvPolynomial (ρ ⊕ (Unit ⊕ Unit)) ℝ) :
    ∃ d e : ℕ, ∃ B : Fin d → Fin e → MvPolynomial ρ ℝ, ∀ x s t,
      eval (Sum.elim x (polynomialGraphCoordinates (fun _ : Unit => s) t)) Q =
        ∑ j : Fin d, (∑ i : Fin e, eval x (B j i) * s^i.val) * t^j.val := by
  obtain ⟨d,e,B,h⟩ := bivariate_family_coefficient_table (fun _ : Unit => Q)
  exact ⟨d,e,B (),h ()⟩

#print axioms bivariate_family_coefficient_table
#print axioms bivariate_coefficient_table
end PaperI.RegularScalarRelation
