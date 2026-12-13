import PaperILean.FiniteSlopesReduction
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace PaperI.FiniteSlopes

open Polynomial
open scoped Topology

noncomputable section

/-- The polynomial extension of (X+1) raised to twice the degree times the composed
polynomial. The definition permits evaluation at the singular slope. -/
noncomputable def doubledHomogenization (g : ℝ[X]) : ℝ[X] :=
  ∑ j ∈ Finset.range (g.natDegree + 1), C (g.coeff j) *
    (C (1 / 4) * X * (X + C 2)) ^ j * (X + 1) ^ (2 * (g.natDegree - j))

noncomputable def slopePolynomial (g : ℝ[X]) (μ : ℕ) : ℝ[X] :=
  (X + 1) ^ μ * doubledHomogenization g

noncomputable def slopeRatio (s : ℝ) : ℝ := s * (s + 2) / (4 * (1 + s) ^ 2)

theorem slopeRatio_eq (s : ℝ) (hs : s ≠ -1) :
    slopeRatio s = 1/4 - 1/(4 * (1+s)^2) := by
  have h : 1 + s ≠ 0 := by intro hz; apply hs; linarith
  unfold slopeRatio
  field_simp
  ring

theorem slopeRatio_lt (s : ℝ) (hs : s ≠ -1) : slopeRatio s < 1/4 := by
  rw [slopeRatio_eq s hs]
  have h : 1 + s ≠ 0 := by intro hz; apply hs; linarith
  have hpos : 0 < 1 / (4 * (1 + s) ^ 2) := by positivity
  linarith

theorem slopeRatio_hasDerivAt (s : ℝ) (hs : s ≠ -1) :
    HasDerivAt slopeRatio (1 / (2 * (1 + s) ^ 3)) s := by
  have h : 1 + s ≠ 0 := by intro hz; apply hs; linarith
  have hlin : HasDerivAt (fun x : ℝ => 1 + x) 1 s := (hasDerivAt_id s).const_add 1
  have hden := (hlin.pow 2).const_mul 4
  have hden_ne : 4 * (1 + s) ^ 2 ≠ 0 := by positivity
  have hquot := (hasDerivAt_const s (1 : ℝ)).div hden hden_ne
  have hsub := (hasDerivAt_const s (1 / 4 : ℝ)).sub hquot
  have hevent : ∀ᶠ x in 𝓝 s, x ≠ -1 := continuousAt_id.eventually_ne hs
  apply (hsub.congr_of_eventuallyEq (hevent.mono fun x hx => slopeRatio_eq x hx)).congr_deriv
  field_simp
  ring

private theorem plus_one_pow_ratio (s : ℝ) (hs : s ≠ -1) (d j : ℕ) (hj : j ≤ d) :
    (s + 1) ^ (2 * d) * (slopeRatio s) ^ j =
      ((1 / 4) * s * (s + 2)) ^ j * (s + 1) ^ (2 * (d - j)) := by
  have h : s + 1 ≠ 0 := by intro hz; apply hs; linarith
  have he : slopeRatio s = ((1 / 4) * s * (s + 2)) / (s + 1) ^ 2 := by
    unfold slopeRatio
    rw [add_comm 1 s]
    field_simp
  rw [he, div_pow, ← pow_mul]
  have hsplit : 2 * d = 2 * (d - j) + 2 * j := by omega
  rw [hsplit, pow_add]
  field_simp
  ring

theorem eval_doubledHomogenization (g : ℝ[X]) (s : ℝ) (hs : s ≠ -1) :
    (doubledHomogenization g).eval s =
      (s + 1) ^ (2 * g.natDegree) * g.eval (slopeRatio s) := by
  rw [doubledHomogenization, eval_finset_sum, eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle : j ≤ g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [eval_mul, eval_C, eval_X, eval_pow, eval_add, eval_one]
  rw [mul_left_comm, plus_one_pow_ratio s hs _ j hle]
  ring

theorem eval_slopePolynomial (g : ℝ[X]) (μ : ℕ) (s : ℝ) (hs : s ≠ -1) :
    (slopePolynomial g μ).eval s =
      (s + 1) ^ (2 * g.natDegree + μ) * g.eval (slopeRatio s) := by
  rw [slopePolynomial, eval_mul, eval_pow, eval_add, eval_X, eval_one,
    eval_doubledHomogenization g s hs, pow_add]
  ring

theorem eval_doubledHomogenization_neg_one (g : ℝ[X]) :
    (doubledHomogenization g).eval (-1) = g.leadingCoeff * (-1 / 4) ^ g.natDegree := by
  simp only [doubledHomogenization, eval_finset_sum, eval_mul, eval_C, eval_X, eval_pow,
    eval_add, eval_one, neg_add_cancel, leadingCoeff]
  rw [Finset.sum_eq_single g.natDegree]
  · rw [show (1 / 4 : ℝ) * (-1) * (-1 + 2) = -1 / 4 by norm_num]
    simp
  · intro j hj hne
    have hjlt : j < g.natDegree :=
      lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hne
    have hpos : 2 * (g.natDegree - j) ≠ 0 := by omega
    simp [zero_pow hpos]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim

theorem eval_slopePolynomial_zero (g : ℝ[X]) (μ : ℕ) :
    (slopePolynomial g μ).eval 0 = g.eval 0 := by
  rw [eval_slopePolynomial g μ 0 (by norm_num)]
  simp [slopeRatio]

theorem natDegree_slopePolynomial_le (g : ℝ[X]) (μ : ℕ) :
    (slopePolynomial g μ).natDegree ≤ 2 * g.natDegree + μ := by
  have hquad : (C (1 / 4) * X * (X + C 2) : ℝ[X]).natDegree ≤ 2 := by
    have hfirst : (C (1 / 4) * X : ℝ[X]).natDegree ≤ 1 := by
      simp
    have hsecond : (X + C 2 : ℝ[X]).natDegree ≤ 1 := le_of_eq (natDegree_X_add_C _)
    exact natDegree_mul_le_of_le hfirst hsecond
  have hHom : (doubledHomogenization g).natDegree ≤ 2 * g.natDegree := by
    unfold doubledHomogenization
    apply natDegree_sum_le_of_forall_le
    intro j hj
    have hj' : j ≤ g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hd₁ : ((C (1/4) * X * (X + C 2) : ℝ[X]) ^ j).natDegree ≤ j * 2 :=
      natDegree_pow_le_of_le j hquad
    have hd₂ : ((X + 1 : ℝ[X]) ^ (2 * (g.natDegree - j))).natDegree =
        2 * (g.natDegree - j) := by
      simpa using natDegree_pow_X_add_C (R := ℝ) (2 * (g.natDegree - j)) 1
    have first : (C (g.coeff j) * (C (1/4) * X * (X + C 2)) ^ j).natDegree ≤ j * 2 := by
      exact (natDegree_C_mul_le _ _).trans hd₁
    exact (natDegree_mul_le_of_le first (le_of_eq hd₂)).trans (by omega)
  unfold slopePolynomial
  have hlin : ((X + 1 : ℝ[X]) ^ μ).natDegree ≤ μ :=
    le_of_eq (by simpa using natDegree_pow_X_add_C (R := ℝ) μ 1)
  exact (natDegree_mul_le_of_le hlin hHom).trans_eq (Nat.add_comm _ _)

theorem rootMultiplicity_slopePolynomial_neg_one {g : ℝ[X]} (hg : g ≠ 0) (μ : ℕ) :
    (slopePolynomial g μ).rootMultiplicity (-1) = μ := by
  have hn : (doubledHomogenization g).eval (-1) ≠ 0 := by
    rw [eval_doubledHomogenization_neg_one]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hg) (pow_ne_zero _ (by norm_num))
  have hp : doubledHomogenization g ≠ 0 := fun h => hn (by simp [h])
  have hm : (doubledHomogenization g).rootMultiplicity (-1) = 0 := rootMultiplicity_eq_zero hn
  have hX : (X + 1 : ℝ[X]) = X - C (-1) := by simp
  rw [slopePolynomial, mul_comm, hX,
    rootMultiplicity_mul_X_sub_C_pow hp, hm, zero_add]

noncomputable def liftedLinear (t : ℝ) : ℝ[X] :=
  C (1 / 4) * X * (X + C 2) - C t * (X + 1) ^ 2

private theorem eval_liftedLinear (t s : ℝ) (hs : s ≠ -1) :
    (liftedLinear t).eval s = (s + 1) ^ 2 * (slopeRatio s - t) := by
  have h : 1 + s ≠ 0 := by intro hz; apply hs; linarith
  simp only [liftedLinear, eval_sub, eval_mul, eval_C, eval_X, eval_add, eval_one, eval_pow]
  unfold slopeRatio
  rw [add_comm s 1]
  field_simp
  ring

private theorem liftedLinear_deriv_ne (s : ℝ) (hs : s ≠ -1) :
    (liftedLinear (slopeRatio s)).derivative.eval s ≠ 0 := by
  have h₁ : s + 1 ≠ 0 := by intro hz; apply hs; linarith
  have h₂ : 1/2 - 2 * slopeRatio s ≠ 0 := by linarith [slopeRatio_lt s hs]
  have he : (liftedLinear (slopeRatio s)).derivative.eval s =
      (s + 1) * (1/2 - 2 * slopeRatio s) := by
    simp [liftedLinear, derivative_mul, derivative_pow, derivative_sub, eval_pow, eval_natCast]
    ring
  rw [he]
  exact mul_ne_zero h₁ h₂

private theorem slopePolynomial_factors {g q : ℝ[X]} (t : ℝ) (m μ : ℕ)
    (hg : g = (X - C t) ^ m * q) (hd : g.natDegree = m + q.natDegree) :
    slopePolynomial g μ =
      (X + 1) ^ μ * (liftedLinear t ^ m * doubledHomogenization q) := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hinf := (Set.infinite_univ : (Set.univ : Set ℝ).Infinite).diff
    (Set.finite_singleton (-1 : ℝ))
  apply hinf.mono
  intro s hs
  have hs' : s ≠ -1 := hs.2
  change (slopePolynomial g μ).eval s = _
  rw [eval_slopePolynomial g μ s hs', hd]
  simp only [eval_mul, eval_pow, eval_add, eval_X, eval_one,
    eval_liftedLinear t s hs', eval_doubledHomogenization q s hs']
  have hv := congrArg (fun h : ℝ[X] => h.eval (slopeRatio s)) hg
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hv
  rw [hv, mul_pow, ← pow_mul, Nat.mul_add, pow_add, pow_add]
  ring

private theorem rootMultiplicity_pow_aux (f : ℝ[X]) (hf : f ≠ 0) (s : ℝ) (m : ℕ) :
    (f ^ m).rootMultiplicity s = m * f.rootMultiplicity s := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hf) hf), ih, Nat.succ_mul]

theorem rootMultiplicity_slopePolynomial_le {g : ℝ[X]} (hg : g ≠ 0)
    (s : ℝ) (hs : s ≠ -1) (μ : ℕ) :
    (slopePolynomial g μ).rootMultiplicity s ≤ g.rootMultiplicity (slopeRatio s) := by
  let t := slopeRatio s
  let m := g.rootMultiplicity t
  let q := g /ₘ (X - C t) ^ m
  have hqeval := eval_divByMonic_pow_rootMultiplicity_ne_zero t hg
  change q.eval t ≠ 0 at hqeval
  have hqn : q ≠ 0 := fun hz => hqeval (by simp [hz])
  have hfactor : g = (X - C t) ^ m * q := (pow_mul_divByMonic_rootMultiplicity_eq g t).symm
  have hdeg : g.natDegree = m + q.natDegree := by
    rw [hfactor, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) hqn, natDegree_pow,
      natDegree_X_sub_C, mul_one]
  have htrans := slopePolynomial_factors t m μ hfactor hdeg
  have hqH : (doubledHomogenization q).eval s ≠ 0 := by
    have hsn : s + 1 ≠ 0 := by intro hz; apply hs; linarith
    rw [eval_doubledHomogenization q s hs]
    exact mul_ne_zero (pow_ne_zero _ hsn) hqeval
  have hqN : doubledHomogenization q ≠ 0 := fun hz => hqH (by simp [hz])
  have hfN : liftedLinear t ≠ 0 := by
    intro hz
    exact liftedLinear_deriv_ne s hs (by change (liftedLinear t).derivative.eval s = _; simp [hz])
  have hlN : (X + 1 : ℝ[X]) ≠ 0 := by exact X_add_C_ne_zero 1
  have hlEval : ((X + 1 : ℝ[X]) ^ μ).eval s ≠ 0 := by
    have hsn : s + 1 ≠ 0 := by intro hz; apply hs; linarith
    simpa [eval_pow] using pow_ne_zero μ hsn
  have hfMult : (liftedLinear t).rootMultiplicity s ≤ 1 := by
    by_contra! hm
    have hz := (one_lt_rootMultiplicity_iff_isRoot hfN).mp hm
    exact liftedLinear_deriv_ne s hs hz.2
  rw [htrans, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hlN) (mul_ne_zero
      (pow_ne_zero _ hfN) hqN)), rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hfN) hqN),
    rootMultiplicity_eq_zero hlEval, rootMultiplicity_eq_zero hqH, zero_add, add_zero,
    rootMultiplicity_pow_aux _ hfN]
  exact (Nat.mul_le_mul_left _ hfMult).trans_eq (Nat.mul_one _)

/-- Conditional part (i) transfer. Only the explicit degree-specific finite-matrix
multiplicity bound to the left of the rational slope image remains as a premise. -/
theorem finiteSlopes_multiplicity_reduction {g : ℝ[X]} (hg : g ≠ 0) (μ : ℕ)
    (hsmall : ∀ t : ℝ, t < 1/4 → g.rootMultiplicity t ≤ 2) :
    (slopePolynomial g μ).rootMultiplicity (-1) = μ ∧
      ∀ s : ℝ, s ≠ -1 → (slopePolynomial g μ).rootMultiplicity s ≤ 2 :=
  ⟨rootMultiplicity_slopePolynomial_neg_one hg μ,
    fun s hs => (rootMultiplicity_slopePolynomial_le hg s hs μ).trans
      (hsmall _ (slopeRatio_lt s hs))⟩

#print axioms finiteSlopes_multiplicity_reduction

end
end PaperI.FiniteSlopes
