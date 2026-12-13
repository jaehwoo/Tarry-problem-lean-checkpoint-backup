import Mathlib.Algebra.MvPolynomial.PDeriv
import PaperILean.RealPolynomialDefinability

noncomputable section

namespace PaperI.StrongAtlas

open MvPolynomial FirstOrder
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

variable {α σ τ ι : Type}

/-- Polynomial with free coefficient parameters on a fixed finite list of
monomials. Repeated exponents are allowed. -/
def rootJetParametricPolynomial [Fintype ι] (exponent : ι → (σ →₀ ℕ)) (index : ι → α) :
    MvPolynomial σ (MvPolynomial α ℝ) :=
  ∑ i : ι, monomial (exponent i) (X (index i))

theorem specialize_rootJetParametricPolynomial [Fintype ι]
    (exponent : ι → (σ →₀ ℕ)) (index : ι → α) (v : α → ℝ) :
    map (eval v) (rootJetParametricPolynomial exponent index) =
      ∑ i : ι, monomial (exponent i) (v (index i)) := by
  simp [rootJetParametricPolynomial, map_monomial]

theorem map_graph_jet_substitution {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (q : σ → MvPolynomial τ R) (E : MvPolynomial σ R) :
    map φ (aeval q E) = aeval (fun i => map φ (q i)) (map φ E) := by
  induction E using MvPolynomial.induction_on with
  | C r => simp [aeval_C, algebraMap_eq]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]

/-- The joint coefficient of the substituted normal-derivative polynomial
is a polynomial in the phase, graph, and external seed coefficient parameters. -/
theorem eval_graph_jet_coefficient (v : α → ℝ)
    (E : MvPolynomial σ (MvPolynomial α ℝ))
    (q : σ → MvPolynomial τ (MvPolynomial α ℝ)) (e : τ →₀ ℕ) :
    eval v (coeff e (aeval q E)) =
      coeff e (aeval (fun i => map (eval v) (q i)) (map (eval v) E)) := by
  rw [← map_graph_jet_substitution, coeff_map]

theorem map_iterated_pderiv {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (s : σ) (r : ℕ) (E : MvPolynomial σ R) :
    map φ (((pderiv s : MvPolynomial σ R → MvPolynomial σ R)^[r]) E) =
      ((pderiv s : MvPolynomial σ S → MvPolynomial σ S)^[r]) (map φ E) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← pderiv_map, ih]

theorem eval_graph_jet_normal_coefficient (v : α → ℝ)
    (E : MvPolynomial σ (MvPolynomial α ℝ))
    (q : σ → MvPolynomial τ (MvPolynomial α ℝ)) (e : τ →₀ ℕ) (s : σ) (r : ℕ) :
    eval v (coeff e (aeval q
      (((pderiv s : MvPolynomial σ (MvPolynomial α ℝ) → MvPolynomial σ (MvPolynomial α ℝ))^[r]) E))) =
      coeff e (aeval (fun i => map (eval v) (q i))
        (((pderiv s : MvPolynomial σ ℝ → MvPolynomial σ ℝ)^[r]) (map (eval v) E))) := by
  rw [eval_graph_jet_coefficient, map_iterated_pderiv]

theorem graph_jet_coefficient_eq_definable
    (E : MvPolynomial σ (MvPolynomial α ℝ))
    (q : σ → MvPolynomial τ (MvPolynomial α ℝ)) (e : τ →₀ ℕ) (target : MvPolynomial α ℝ) :
    (Set.univ : Set ℝ).Definable Language.ring {v : α → ℝ |
      coeff e (aeval (fun i => map (eval v) (q i)) (map (eval v) E)) = eval v target} := by
  convert realPolynomial_zero_definable (coeff e (aeval q E) - target) using 1
  ext v
  simp only [Set.mem_setOf_eq, map_sub, eval_graph_jet_coefficient, sub_eq_zero]

theorem graph_jet_normal_coefficients_eq_definable [Fintype ι]
    (E : MvPolynomial σ (MvPolynomial α ℝ))
    (q : σ → MvPolynomial τ (MvPolynomial α ℝ)) (exponent : ι → (τ →₀ ℕ))
    (s : σ) (r : ι → ℕ) (target : ι → MvPolynomial α ℝ) :
    (Set.univ : Set ℝ).Definable Language.ring {v : α → ℝ | ∀ j : ι,
      coeff (exponent j) (aeval (fun i => map (eval v) (q i))
        (((pderiv s : MvPolynomial σ ℝ → MvPolynomial σ ℝ)^[r j]) (map (eval v) E))) =
          eval v (target j)} := by
  refine realDefinable_finite_all (fun j => ?_)
  simpa only [map_iterated_pderiv] using
    graph_jet_coefficient_eq_definable
      (((pderiv s : MvPolynomial σ (MvPolynomial α ℝ) → MvPolynomial σ (MvPolynomial α ℝ))^[r j]) E)
      q (exponent j) (target j)

end PaperI.StrongAtlas
