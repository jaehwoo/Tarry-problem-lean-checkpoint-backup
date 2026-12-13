import PaperILean.FiniteSlopesQuadraticCovariance
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Support

/-! Exact polynomial factors for square matrices of the literal fixed-graph
Taylor entries. The ordinary coefficients use only paired outer powers.
The weighted factor follows from the second, anisotropic index balance. -/

noncomputable section

namespace PaperI.StrongAtlas

open PaperI.FiniteSlopes.Quadratic
open scoped Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev NormalIndex := ℕ × ℕ × ℕ

private def quadraticReadout (rows cols : ι → NormalIndex) (A b C : ℝ) : Matrix ι ι ℝ :=
  fun i j => entry (rows i) (cols j) A b C

private def quadraticChoices (rows cols : ι → NormalIndex) (σ : Equiv.Perm ι) :
    Finset (ι → NormalIndex) :=
  Fintype.piFinset (fun i => connectedPowers (rows (σ i)) (cols i))

private def quadraticWeight (cols : ι → NormalIndex) (p : ι → NormalIndex) : ℝ :=
  ∏ i, (entryFactor (cols i) (p i) : ℝ)

private def firstPowers (p : ι → NormalIndex) : ℕ := ∑ i, (p i).1
private def middlePowers (p : ι → NormalIndex) : ℕ := ∑ i, (p i).2.1
private def lastPowers (p : ι → NormalIndex) : ℕ := ∑ i, (p i).2.2

private theorem quadraticReadout_expansion (rows cols : ι → NormalIndex) (A b C : ℝ) :
    (quadraticReadout rows cols A b C).det =
      ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ p ∈ quadraticChoices rows cols σ,
          quadraticWeight cols p * A ^ firstPowers p * b ^ middlePowers p * C ^ lastPowers p := by
  rw [Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  simp only [quadraticReadout, entry, quadraticChoices, Finset.prod_univ_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [quadraticWeight, firstPowers, middlePowers, lastPowers, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

private theorem sums_in_quadratic_choice {rows cols : ι → NormalIndex}
    {σ : Equiv.Perm ι} {p : ι → NormalIndex} (hp : p ∈ quadraticChoices rows cols σ) :
    (firstPowers p + middlePowers p + lastPowers p + ∑ i, (rows i).1) = ∑ i, (cols i).1 ∧
    (2 * firstPowers p + middlePowers p + ∑ i, (cols i).2.1) = ∑ i, (rows i).2.1 ∧
    (middlePowers p + 2 * lastPowers p + ∑ i, (cols i).2.2) = ∑ i, (rows i).2.2 := by
  have h (i : ι) := mem_connectedPowers.mp (Fintype.mem_piFinset.mp hp i)
  have h₀ := congrArg (fun f : ι → ℕ => ∑ i, f i) (funext fun i => (h i).1)
  have h₁ := congrArg (fun f : ι → ℕ => ∑ i, f i) (funext fun i => (h i).2.1)
  have h₂ := congrArg (fun f : ι → ℕ => ∑ i, f i) (funext fun i => (h i).2.2)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h₀ h₁ h₂
  exact ⟨by simpa only [firstPowers, middlePowers, lastPowers,
      Equiv.sum_comp σ (fun r => (rows r).1)] using h₀,
    by simpa only [firstPowers, middlePowers,
      Equiv.sum_comp σ (fun r => (rows r).2.1)] using h₁,
    by simpa only [middlePowers, lastPowers,
      Equiv.sum_comp σ (fun r => (rows r).2.2)] using h₂⟩

private def ordinaryQuadraticPolynomial (rows cols : ι → NormalIndex) : ℝ[X] :=
  ∑ σ : Equiv.Perm ι, Polynomial.C (((Equiv.Perm.sign σ : ℤ) : ℝ)) *
    ∑ p ∈ quadraticChoices rows cols σ, Polynomial.monomial (firstPowers p) (quadraticWeight cols p)

private theorem ordinaryQuadraticPolynomial_eval (rows cols : ι → NormalIndex) (A : ℝ) :
    (ordinaryQuadraticPolynomial rows cols).eval A = (quadraticReadout rows cols A 1 1).det := by
  rw [quadraticReadout_expansion]
  simp [ordinaryQuadraticPolynomial, Polynomial.eval_finset_sum, Polynomial.eval_monomial]

private theorem ordinary_powers {rows cols : ι → NormalIndex} {t : ℕ}
    (hn : (∑ l, (cols l).1) = (∑ k, (rows k).1) + t)
    (hy : (∑ k, (rows k).2.1) = (∑ l, (cols l).2.1) + t)
    {σ : Equiv.Perm ι} {p : ι → NormalIndex} (hp : p ∈ quadraticChoices rows cols σ) :
    firstPowers p = lastPowers p ∧ middlePowers p = t-2*firstPowers p ∧ 2*firstPowers p ≤ t := by
  obtain ⟨h₀,h₁,_⟩ := sums_in_quadratic_choice hp
  omega

private theorem ordinaryQuadraticPolynomial_degree {rows cols : ι → NormalIndex} {t : ℕ}
    (hn : (∑ l, (cols l).1) = (∑ k, (rows k).1) + t)
    (hy : (∑ k, (rows k).2.1) = (∑ l, (cols l).2.1) + t) :
    (ordinaryQuadraticPolynomial rows cols).natDegree ≤ t / 2 := by
  unfold ordinaryQuadraticPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  refine (Polynomial.natDegree_mul_le.trans ?_)
  rw [Polynomial.natDegree_C, zero_add]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro p hp
  exact (Polynomial.natDegree_monomial_le _).trans (by
    have h := (ordinary_powers hn hy hp).2.2
    omega)

private theorem ordinaryQuadraticPolynomial_coeff {rows cols : ι → NormalIndex} (j : ℕ) :
    (ordinaryQuadraticPolynomial rows cols).coeff j =
      ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ p ∈ quadraticChoices rows cols σ,
          if firstPowers p = j then quadraticWeight cols p else 0 := by
  simp [ordinaryQuadraticPolynomial, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_monomial]

theorem quadratic_readout_ordinary_factor (rows cols : ι → NormalIndex) (t : ℕ)
    (hn : (∑ l, (cols l).1) = (∑ k, (rows k).1) + t)
    (hy : (∑ k, (rows k).2.1) = (∑ l, (cols l).2.1) + t)
    (h0 : (Matrix.of fun i j => entry (rows i) (cols j) 0 1 0).det ≠ 0) :
    ∃ g : ℝ[X], g.eval 0 ≠ 0 ∧ g.natDegree ≤ t / 2 ∧
      (∀ A b C : ℝ, (Matrix.of fun i j => entry (rows i) (cols j) A b C).det =
        ∑ j ∈ Finset.range (t / 2 + 1), g.coeff j * (A*C)^j * b^(t-2*j)) ∧
      (∀ A b C : ℝ, b ≠ 0 →
        (Matrix.of fun i j => entry (rows i) (cols j) A b C).det = b^t * g.eval (A*C/b^2)) := by
  classical
  refine ⟨ordinaryQuadraticPolynomial rows cols, ?_, ordinaryQuadraticPolynomial_degree hn hy, ?_, ?_⟩
  · rw [ordinaryQuadraticPolynomial_eval]
    change (quadraticReadout rows cols 0 1 0).det ≠ 0 at h0
    suffices he : (quadraticReadout rows cols 0 1 1).det =
        (quadraticReadout rows cols 0 1 0).det by rwa [he]
    rw [quadraticReadout_expansion, quadraticReadout_expansion]
    apply Finset.sum_congr rfl
    intro σ _
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    rw [← (ordinary_powers hn hy hp).1]
    simp only [one_pow,mul_one]
    by_cases h : firstPowers p = 0
    · simp [h]
    · simp [zero_pow h]
  · intro A b C
    change (quadraticReadout rows cols A b C).det = _
    rw [quadraticReadout_expansion]
    simp only [ordinaryQuadraticPolynomial_coeff, Finset.sum_mul, mul_assoc, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨hl,hm,hpLe⟩ := ordinary_powers hn hy hp
    rw [Finset.sum_eq_single (firstPowers p)]
    · simp only [eq_self, if_true, hm, ← hl, mul_pow]
      ring
    · intro j _ hj
      simp [Ne.symm hj]
    · intro h
      have hs : firstPowers p ∈ Finset.range (t/2+1) := Finset.mem_range.mpr (by omega)
      exact (h hs).elim
  · intro A b C hb
    change (quadraticReadout rows cols A b C).det = _
    rw [ordinaryQuadraticPolynomial_eval, quadraticReadout_expansion, quadraticReadout_expansion,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨hl,hm,hpLe⟩ := ordinary_powers hn hy hp
    have hsum : t = (t-2*firstPowers p) + 2*firstPowers p := by omega
    have hpow : b ^ t = b ^ (t-2*firstPowers p) * (b ^ 2) ^ firstPowers p := by
      conv_lhs => rw [hsum, pow_add, pow_mul]
    have hcancel : (b ^ 2) ^ firstPowers p ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hb)
    simp only [one_pow,mul_one,hm,← hl,div_pow, mul_pow]
    rw [hpow]
    field_simp [hcancel]
    ring

theorem quadratic_readout_weighted_factor (rows cols : ι → NormalIndex) (t : ℕ)
    (hn : (∑ l, (cols l).1) = (∑ k, (rows k).1) + t)
    (hz : (∑ k, (rows k).2.2) = ∑ l, (cols l).2.2)
    (h0 : (Matrix.of fun i j => entry (rows i) (cols j) 1 0 0).det ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ A b C : ℝ,
      (Matrix.of fun i j => entry (rows i) (cols j) A b C).det = c * A^t := by
  refine ⟨(Matrix.of fun i j => entry (rows i) (cols j) 1 0 0).det,h0,?_⟩
  intro A b C
  change (quadraticReadout rows cols A b C).det = (quadraticReadout rows cols 1 0 0).det * A^t
  rw [quadraticReadout_expansion, quadraticReadout_expansion, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  rw [mul_assoc,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨h₀,_,h₂⟩ := sums_in_quadratic_choice hp
  have hm : middlePowers p = 0 := by omega
  have hl : lastPowers p = 0 := by omega
  have hf : firstPowers p = t := by omega
  simp [hm,hl,hf]

end PaperI.StrongAtlas
