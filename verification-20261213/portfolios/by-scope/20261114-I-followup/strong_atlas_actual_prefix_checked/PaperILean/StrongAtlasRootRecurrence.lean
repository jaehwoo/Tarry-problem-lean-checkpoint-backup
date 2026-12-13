import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Matrix.Notation
import Mathlib.Data.Real.Basic

noncomputable section

namespace PaperI.StrongAtlas

open MvPolynomial

private theorem constantCoeff_substitution {σ τ : Type}
    (u : σ → MvPolynomial τ ℝ) (P : MvPolynomial σ ℝ) :
    constantCoeff (aeval u P) = eval (fun i => constantCoeff (u i)) P := by
  let φ : MvPolynomial σ ℝ →+* ℝ := constantCoeff.comp (aeval u).toRingHom
  let ψ : MvPolynomial σ ℝ →+* ℝ := eval (fun i => constantCoeff (u i))
  change φ P = ψ P
  have h : φ = ψ := MvPolynomial.ringHom_ext
    (fun r => by simp [φ, ψ, aeval_C, algebraMap_eq])
    (fun i => by simp [φ, ψ])
  rw [h]

/-- Substitute two graphs differing in one coordinate. The constant term of
the divided difference is the partial derivative evaluated at their common center. -/
theorem graph_root_divided_difference {σ τ : Type}
    (P : MvPolynomial σ ℝ) (s : σ) (u v : σ → MvPolynomial τ ℝ)
    (hfix : ∀ i, i ≠ s → u i = v i)
    (hcenter : ∀ i, constantCoeff (u i) = constantCoeff (v i)) :
    ∃ Q : MvPolynomial τ ℝ,
      aeval u P - aeval v P = (u s - v s) * Q ∧
      constantCoeff Q = eval (fun i => constantCoeff (u i)) (pderiv s P) := by
  classical
  let center : σ → ℝ := fun i => constantCoeff (u i)
  have hv (P : MvPolynomial σ ℝ) : constantCoeff (aeval v P) = eval center P := by
    rw [constantCoeff_substitution, show (fun i => constantCoeff (v i)) = center from
      funext fun i => (hcenter i).symm]
  change ∃ Q : MvPolynomial τ ℝ, aeval u P - aeval v P = (u s - v s) * Q ∧
    constantCoeff Q = eval center (pderiv s P)
  induction P using MvPolynomial.induction_on with
  | C r => exact ⟨0, by simp, by simp⟩
  | add P R hP hR =>
    obtain ⟨Q, hQ, hCQ⟩ := hP
    obtain ⟨S, hS, hCS⟩ := hR
    refine ⟨Q + S, ?_, by simp [hCQ, hCS]⟩
    rw [map_add, map_add, add_sub_add_comm, hQ, hS, mul_add]
  | mul_X P i hP =>
    obtain ⟨Q, hQ, hCQ⟩ := hP
    by_cases hi : i = s
    · subst i
      refine ⟨Q * u s + aeval v P, ?_, ?_⟩
      · simp only [map_mul, aeval_X]
        calc
          _ = (aeval u P - aeval v P) * u s + (u s - v s) * aeval v P := by ring
          _ = _ := by rw [hQ]; ring
      · simp [pderiv_mul, hCQ, hv, center, mul_comm, add_comm]
    · refine ⟨Q * u i, ?_, ?_⟩
      · rw [map_mul, map_mul, aeval_X, aeval_X, ← hfix i hi, ← sub_mul, hQ, mul_assoc]
      · simp [pderiv_mul, pderiv_X_of_ne hi, hCQ, center, mul_comm]

private theorem coeff_mul_at_first_degree {τ : Type} (P Q : MvPolynomial τ ℝ)
    (e : τ →₀ ℕ) (hlow : ∀ d : τ →₀ ℕ, d.degree < e.degree → coeff d P = 0) :
    coeff e (P * Q) = coeff e P * constantCoeff Q := by
  classical
  rw [coeff_mul, constantCoeff_eq, Finset.sum_eq_single (e, 0)]
  · intro ij hij hne
    have hsum := Finset.mem_antidiagonal.mp hij
    have hzero : ij.2 ≠ 0 := by
      intro hz
      have he : ij.1 = e := by simpa [hz] using hsum
      exact hne (Prod.ext he hz)
    have hpos : 0 < ij.2.degree :=
      Nat.pos_of_ne_zero (fun hz => hzero ((Finsupp.degree_eq_zero_iff _).mp hz))
    have hdeg := congrArg Finsupp.degree hsum
    rw [Finsupp.degree_add] at hdeg
    rw [hlow _ (by omega), zero_mul]
  · simp

/-- At a regular center, the root equations through degree `N` determine the
graph jet through degree `N` once the external coordinate polynomials are fixed. -/
theorem regular_graph_root_jet_unique_of_substitution {σ τ : Type}
    (N : ℕ) (P : MvPolynomial σ ℝ) (s : σ) (u v : σ → MvPolynomial τ ℝ)
    (hfix : ∀ i, i ≠ s → u i = v i)
    (hcenter : ∀ i, constantCoeff (u i) = constantCoeff (v i))
    (hp : eval (fun i => constantCoeff (u i)) (pderiv s P) ≠ 0)
    (heq : ∀ e : τ →₀ ℕ, e.degree ≤ N → coeff e (aeval u P) = 0)
    (heq' : ∀ e : τ →₀ ℕ, e.degree ≤ N → coeff e (aeval v P) = 0) :
    ∀ e : τ →₀ ℕ, e.degree ≤ N → coeff e (u s) = coeff e (v s) := by
  obtain ⟨Q, hQ, hCQ⟩ := graph_root_divided_difference P s u v hfix hcenter
  have hvanish (n : ℕ) : ∀ e : τ →₀ ℕ, e.degree = n → n ≤ N → coeff e (u s - v s) = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro e he hle
      have hlow (d : τ →₀ ℕ) (hd : d.degree < e.degree) : coeff d (u s - v s) = 0 :=
        ih d.degree (by omega) d rfl (by omega)
      have hprod := coeff_mul_at_first_degree (u s - v s) Q e hlow
      rw [← hQ, coeff_sub, heq e (he ▸ hle), heq' e (he ▸ hle), sub_self] at hprod
      exact (mul_eq_zero.mp hprod.symm).resolve_right (hCQ.symm ▸ hp)
  intro e he
  have h := hvanish e.degree e rfl he
  rwa [coeff_sub, sub_eq_zero] at h

theorem regular_graph_root_jet_unique (N : ℕ) (P : MvPolynomial (Fin 3) ℝ)
    (c c' ψ₀ ψ₁ : MvPolynomial (Fin 2) ℝ) (a : ℝ)
    (hc : constantCoeff c = a) (hc' : constantCoeff c' = a)
    (hψ₀ : constantCoeff ψ₀ = 0) (hψ₁ : constantCoeff ψ₁ = 0)
    (hp : eval ![a, 0, 0] (pderiv 0 P) ≠ 0)
    (heq : ∀ e : Fin 2 →₀ ℕ, e.degree ≤ N → coeff e (aeval ![c, ψ₀, ψ₁] P) = 0)
    (heq' : ∀ e : Fin 2 →₀ ℕ, e.degree ≤ N → coeff e (aeval ![c', ψ₀, ψ₁] P) = 0) :
    ∀ e : Fin 2 →₀ ℕ, e.degree ≤ N → coeff e c = coeff e c' := by
  have hfix (i : Fin 3) (hi : i ≠ 0) : ![c, ψ₀, ψ₁] i = ![c', ψ₀, ψ₁] i := by
    fin_cases i <;> simp_all
  have hcenter (i : Fin 3) : constantCoeff (![c, ψ₀, ψ₁] i) = constantCoeff (![c', ψ₀, ψ₁] i) := by
    fin_cases i <;> simp [hc, hc']
  have hpoint : (fun i : Fin 3 => constantCoeff (![c, ψ₀, ψ₁] i)) = ![a, 0, 0] := by
    funext i
    fin_cases i <;> simp [hc, hψ₀, hψ₁]
  have h := regular_graph_root_jet_unique_of_substitution N P 0 ![c, ψ₀, ψ₁] ![c', ψ₀, ψ₁]
    hfix hcenter (hpoint.symm ▸ hp) heq heq'
  exact h

end PaperI.StrongAtlas
