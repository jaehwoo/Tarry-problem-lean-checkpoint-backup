import PaperILean.StrongAtlasRootJetPolynomial
import PaperILean.StrongAtlasJetAlgebra
import Mathlib.Data.Finsupp.Weight

noncomputable section

namespace PaperI.StrongAtlas

open MvPolynomial
open StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity

abbrev TangentExponent (N : ℕ) := {e : Fin 2 →₀ ℕ // e.degree ≤ N}

noncomputable instance tangentExponentFintype (N : ℕ) : Fintype (TangentExponent N) :=
  (Finsupp.finite_of_degree_le N).fintype

def tangentJetPolynomial (N : ℕ) (a : TangentExponent N → ℝ) : BiPoly :=
  ∑ e : TangentExponent N, monomial e.val (a e)

theorem coeff_tangentJetPolynomial (N : ℕ) (a : TangentExponent N → ℝ) (e : TangentExponent N) :
    coeff e.val (tangentJetPolynomial N a) = a e := by
  classical
  simp only [tangentJetPolynomial, coeff_sum, coeff_monomial, Subtype.val_inj, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem coeff_tangentJetPolynomial_high (N : ℕ) (a : TangentExponent N → ℝ) (e : Fin 2 →₀ ℕ)
    (he : N < e.degree) : coeff e (tangentJetPolynomial N a) = 0 := by
  classical
  rw [tangentJetPolynomial, coeff_sum]
  apply Finset.sum_eq_zero
  intro f _
  rw [coeff_monomial, if_neg]
  intro hf
  exact (not_le_of_gt he) (hf ▸ f.property)

theorem tangentJetPolynomial_eq_of_supported (N : ℕ) (P : BiPoly)
    (hP : ∀ e : Fin 2 →₀ ℕ, N < e.degree → coeff e P = 0) :
    tangentJetPolynomial N (fun e => coeff e.val P) = P := by
  ext e
  by_cases he : e.degree ≤ N
  · exact coeff_tangentJetPolynomial N (fun d => coeff d.val P) ⟨e,he⟩
  · rw [coeff_tangentJetPolynomial_high _ _ _ (lt_of_not_ge he), hP _ (lt_of_not_ge he)]

theorem constantCoeff_tangentJetPolynomial (N : ℕ) (a : TangentExponent N → ℝ) :
    constantCoeff (tangentJetPolynomial N a) = a ⟨0, by simp⟩ :=
  coeff_tangentJetPolynomial N a ⟨0, by simp⟩

theorem specialize_tangentJetPolynomial_parameters {α : Type} (N : ℕ)
    (index : TangentExponent N → α) (v : α → ℝ) :
    map (eval v) (rootJetParametricPolynomial (fun e : TangentExponent N => e.val) index) =
      tangentJetPolynomial N (v ∘ index) :=
  specialize_rootJetParametricPolynomial _ index v

theorem totalDegree_tangentTaylorPolynomial_le (N : ℕ) (f : Tangent → ℝ) :
    (tangentTaylorPolynomial N f).totalDegree ≤ N := by
  classical
  unfold tangentTaylorPolynomial
  apply totalDegree_finsetSum_le
  intro n hn
  have hn' : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  apply totalDegree_finsetSum_le
  intro a _
  apply (totalDegree_mul _ _).trans
  simp only [totalDegree_C, zero_add]
  apply (totalDegree_finset_prod _ _).trans
  simpa [totalDegree_X] using hn'

theorem tangentTaylorPolynomial_eq_tangentJetPolynomial (N : ℕ) (f : Tangent → ℝ) :
    tangentTaylorPolynomial N f =
      tangentJetPolynomial N (fun e => coeff e.val (tangentTaylorPolynomial N f)) := by
  symm
  apply tangentJetPolynomial_eq_of_supported
  intro e he
  apply coeff_eq_zero_of_totalDegree_lt
  exact (totalDegree_tangentTaylorPolynomial_le N f).trans_lt he

theorem constantCoeff_tangentTaylorPolynomial (N : ℕ) (f : Tangent → ℝ)
    (hf : ContDiffAt ℝ (N : WithTop ℕ∞) f 0) :
    constantCoeff (tangentTaylorPolynomial N f) = f 0 := by
  rw [← MvPolynomial.eval_zero]
  exact tangentTaylorPolynomial_value N f hf

end PaperI.StrongAtlas
