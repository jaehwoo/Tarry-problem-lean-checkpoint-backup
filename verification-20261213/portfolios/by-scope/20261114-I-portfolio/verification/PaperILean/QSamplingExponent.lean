import PaperILean.TotalDegreeTransfer
import PaperILean.SelectedRowWeightArithmetic
import PaperILean.RowTransferSelection

/-! Cumulative coordinate support and the diagonal exponent for the literal Q samples. -/
noncomputable section
open scoped BigOperators
namespace PaperI.QSamplingExponent

open TotalDegreeTransfer

local instance (k : ℕ) : DecidableEq (MonomialIndex k) := Classical.decEq _

/-- The full I1683 matrix at arbitrary fixed real nodes. -/
def sampleMatrix {M : ℕ} (k : ℕ) (nodes : Fin M → ℝ) :
    Matrix (Fin M × MonomialIndex k) (MonomialIndex k) ℝ :=
  fun r μ => MvPolynomial.coeff (monomialExponent r.2)
    (monomialImage (TotalDegreeTransfer.affineCoordinate (nodes r.1)) (monomialExponent μ))

@[simp] theorem sampleMatrix_integer_nodes (k M : ℕ) :
    sampleMatrix k (fun j : Fin M => (j.val : ℝ)) = QMatrix k M := rfl

private def prefixDegree (s : Fin 3) (e : Fin 3 →₀ ℕ) : ℕ :=
  ∑ i : Fin 3, if i ≤ s then e i else 0

private theorem prefix_add (s : Fin 3) (a b : Fin 3 →₀ ℕ) :
    prefixDegree s (a+b) = prefixDegree s a + prefixDegree s b := by
  unfold prefixDegree
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

private def BoundedPrefix (s : Fin 3) (p : Poly) (bound : ℕ) : Prop :=
  ∀ d, MvPolynomial.coeff d p ≠ 0 → prefixDegree s d ≤ bound

private theorem bound_add {s : Fin 3} {p q : Poly} {b : ℕ}
    (hp : BoundedPrefix s p b) (hq : BoundedPrefix s q b) :
    BoundedPrefix s (p+q) b := by
  intro d hd
  by_cases h : MvPolynomial.coeff d p = 0
  · apply hq d
    simpa [MvPolynomial.coeff_add, h] using hd
  · exact hp d h

private theorem bound_mono {s : Fin 3} {p : Poly} {b c : ℕ}
    (h : b ≤ c) (hp : BoundedPrefix s p b) : BoundedPrefix s p c :=
  fun d hd => (hp d hd).trans h

private theorem bound_C (s : Fin 3) (a : ℝ) : BoundedPrefix s (MvPolynomial.C a) 0 := by
  intro d hd
  classical
  by_cases h : d = 0
  · simp [h, prefixDegree]
  · simp [MvPolynomial.coeff_C, h, Ne.symm h] at hd

private theorem bound_X (s i : Fin 3) (a : ℝ) :
    BoundedPrefix s (MvPolynomial.C a * MvPolynomial.X i) (if i ≤ s then 1 else 0) := by
  intro d hd
  classical
  have h : Finsupp.single i 1 = d := by
    by_contra hn
    simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X', hn] at hd
  rw [← h]
  unfold prefixDegree
  have he : (fun j : Fin 3 => if j ≤ s then (Finsupp.single i 1 : Fin 3 →₀ ℕ) j else 0) =
      fun j => if i = j then (if i ≤ s then 1 else 0) else 0 := by
    funext j
    by_cases hij : i = j
    · simp [← hij]
    · simp [Finsupp.single_apply, hij, Ne.symm hij]
  simp [he]

private theorem bound_X₁ (s i : Fin 3) :
    BoundedPrefix s (MvPolynomial.X i) (if i ≤ s then 1 else 0) := by
  simpa using bound_X s i 1

private theorem bound_mul {s : Fin 3} {p q : Poly} {a b : ℕ}
    (hp : BoundedPrefix s p a) (hq : BoundedPrefix s q b) :
    BoundedPrefix s (p*q) (a+b) := by
  intro d hd
  classical
  rw [MvPolynomial.coeff_mul] at hd
  obtain ⟨⟨j,l⟩, hjl, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  obtain ⟨hj, hl⟩ := mul_ne_zero_iff.mp hne
  have hsum : j + l = d := (Finset.mem_antidiagonal.mp hjl)
  rw [← hsum, prefix_add]
  exact Nat.add_le_add (hp j hj) (hq l hl)

private theorem bound_pow {s : Fin 3} {p : Poly} {b : ℕ}
    (hp : BoundedPrefix s p b) (n : ℕ) : BoundedPrefix s (p^n) (b*n) := by
  induction n with
  | zero => simpa using bound_C s 1
  | succ n ih =>
      rw [pow_succ, Nat.mul_succ]
      exact bound_mul ih hp

private theorem indicator_le (s i j : Fin 3) (hij : i ≤ j) :
    (if j ≤ s then 1 else 0 : ℕ) ≤ (if i ≤ s then 1 else 0 : ℕ) := by
  split_ifs with h₁ h₂
  · rfl
  · exact False.elim (h₂ (hij.trans h₁))
  · omega
  · rfl

private theorem affine_bound (s i : Fin 3) (t : ℝ) :
    BoundedPrefix s (TotalDegreeTransfer.affineCoordinate t i) (if i ≤ s then 1 else 0) := by
  fin_cases i
  · change BoundedPrefix s
      (MvPolynomial.X 0 + MvPolynomial.C t * MvPolynomial.X 1 +
        MvPolynomial.C (t^2/2) * MvPolynomial.X 2 + MvPolynomial.C (t^3/6)) _
    apply bound_add
    · apply bound_add
      · apply bound_add (bound_X₁ s 0)
        exact bound_mono (indicator_le s 0 1 (by decide)) (bound_X s 1 t)
      · exact bound_mono (indicator_le s 0 2 (by decide)) (bound_X s 2 (t^2/2))
    · exact bound_mono (Nat.zero_le _) (bound_C s _)
  · change BoundedPrefix s
      (MvPolynomial.X 1 + MvPolynomial.C t * MvPolynomial.X 2 + MvPolynomial.C (t^2/2)) _
    apply bound_add
    · exact bound_add (bound_X₁ s 1)
        (bound_mono (indicator_le s 1 2 (by decide)) (bound_X s 2 t))
    · exact bound_mono (Nat.zero_le _) (bound_C s _)
  · change BoundedPrefix s (MvPolynomial.X 2 + MvPolynomial.C t) _
    exact bound_add (bound_X₁ s 2) (bound_mono (Nat.zero_le _) (bound_C s t))

private theorem monomial_bound (s : Fin 3) (t : ℝ) (e : Fin 3 →₀ ℕ) :
    BoundedPrefix s (monomialImage (TotalDegreeTransfer.affineCoordinate t) e) (prefixDegree s e) := by
  unfold monomialImage
  have h := bound_mul (bound_mul (bound_pow (affine_bound s 0 t) (e 0))
    (bound_pow (affine_bound s 1 t) (e 1))) (bound_pow (affine_bound s 2 t) (e 2))
  have hw : (if 0 ≤ s then 1 else 0) * e 0 + (if 1 ≤ s then 1 else 0) * e 1 +
      (if 2 ≤ s then 1 else 0) * e 2 = prefixDegree s e := by
    simp only [prefixDegree, Fin.sum_univ_three]
    split_ifs <;> simp [Nat.add_assoc]
  rwa [hw] at h

/-- The three original inequalities in I1888, expressed by the three prefixes. -/
theorem sample_entry_prefix_le {k M : ℕ} (nodes : Fin M → ℝ)
    (r : Fin M × MonomialIndex k) (μ : MonomialIndex k)
    (h : sampleMatrix k nodes r μ ≠ 0) :
    ∀ s : Fin 3, prefixDegree s (monomialExponent r.2) ≤ prefixDegree s (monomialExponent μ) :=
  fun s => monomial_bound s (nodes r.1) (monomialExponent μ) (monomialExponent r.2) h

/-- The three raw output-coordinate sums in I1688. -/
def coordinateTotal {k M : ℕ} (ρ : MonomialIndex k → Fin M × MonomialIndex k)
    (i : Fin 3) : ℝ :=
  ∑ α : MonomialIndex k, (monomialExponent (ρ α).2 i : ℝ)

/-- Determinant exponent I1695 at diagonal weights `(a,b,c)`. -/
def diagonalExponent {k M : ℕ} (ρ : MonomialIndex k → Fin M × MonomialIndex k)
    (a b c : ℝ) : ℝ :=
  ((chi k : ℝ) - coordinateTotal ρ 0) * a +
  ((chi k : ℝ) - coordinateTotal ρ 1) * b +
  ((chi k : ℝ) - coordinateTotal ρ 2) * c

/-- I1890 follows from one nonzero determinant permutation and each I1888 prefixDegree. -/
theorem nonnegative_prefix_gains {k M : ℕ} (nodes : Fin M → ℝ)
    (ρ : MonomialIndex k → Fin M × MonomialIndex k)
    (hminor : ((sampleMatrix k nodes).submatrix ρ id).det ≠ 0) :
    0 ≤ (chi k : ℝ) - coordinateTotal ρ 0 ∧
    0 ≤ 2 * (chi k : ℝ) - coordinateTotal ρ 0 - coordinateTotal ρ 1 ∧
    0 ≤ 3 * (chi k : ℝ) - coordinateTotal ρ 0 - coordinateTotal ρ 1 - coordinateTotal ρ 2 := by
  classical
  rw [Matrix.det_apply] at hminor
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hminor
  have hprod : (∏ i : MonomialIndex k, sampleMatrix k nodes (ρ (σ i)) i) ≠ 0 := by
    intro hz
    apply hσ
    change Equiv.Perm.sign σ • (∏ i : MonomialIndex k, sampleMatrix k nodes (ρ (σ i)) i) = 0
    rw [hz, smul_zero]
  have hentries (i : MonomialIndex k) := Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)
  have hsum (s : Fin 3) :
      (∑ α : MonomialIndex k, (prefixDegree s (monomialExponent (ρ α).2) : ℝ)) ≤
      ∑ α : MonomialIndex k, (prefixDegree s (monomialExponent α) : ℝ) := by
    rw [← Equiv.sum_comp σ (fun α : MonomialIndex k => (prefixDegree s (monomialExponent (ρ α).2) : ℝ))]
    apply Finset.sum_le_sum
    intro i _
    exact_mod_cast sample_entry_prefix_le nodes (ρ (σ i)) i (hentries i) s
  have h0 := hsum 0
  have h1 := hsum 1
  have h2 := hsum 2
  have hs (i : Fin 3) : (∑ α : MonomialIndex k, (monomialExponent α i : ℝ)) = chi k :=
    SelectedRowWeightArithmetic.real_monomial_coordinate_sum k i
  have p0 (d : Fin 3 →₀ ℕ) : prefixDegree 0 d = d 0 := by
    have h10 : ¬ (1 : Fin 3) ≤ 0 := by decide
    have h20 : ¬ (2 : Fin 3) ≤ 0 := by decide
    simp [prefixDegree, Fin.sum_univ_three, h10, h20]
  have p1 (d : Fin 3 →₀ ℕ) : prefixDegree 1 d = d 0 + d 1 := by
    have h01 : (0 : Fin 3) ≤ 1 := by decide
    have h21 : ¬ (2 : Fin 3) ≤ 1 := by decide
    simp [prefixDegree, Fin.sum_univ_three, h01, h21]
  have p2 (d : Fin 3 →₀ ℕ) : prefixDegree 2 d = d 0 + d 1 + d 2 := by
    have h02 : (0 : Fin 3) ≤ 2 := by decide
    have h12 : (1 : Fin 3) ≤ 2 := by decide
    simp [prefixDegree, Fin.sum_univ_three, h02, h12]
  simp only [p0, hs] at h0
  simp only [p1, Nat.cast_add, Finset.sum_add_distrib, hs] at h1
  simp only [p2, Nat.cast_add, Finset.sum_add_distrib, hs] at h2
  simp only [coordinateTotal]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The determinant exponent for nonnegative gaps is at least the minimum gap
multiplied by the determinant exponent at natural weights `(3,2,1)`. -/
theorem anisotropic_ge_natural {k M : ℕ} (nodes : Fin M → ℝ)
    (ρ : MonomialIndex k → Fin M × MonomialIndex k)
    (hminor : ((sampleMatrix k nodes).submatrix ρ id).det ≠ 0) (u v w : ℝ) :
    min u (min v w) * diagonalExponent ρ 3 2 1 ≤
      diagonalExponent ρ (u+v+w) (v+w) w := by
  obtain ⟨h1,h2,h3⟩ := nonnegative_prefix_gains nodes ρ hminor
  let g := min u (min v w)
  have hu : g ≤ u := min_le_left _ _
  have hv : g ≤ v := (min_le_right _ _).trans (min_le_left _ _)
  have hw : g ≤ w := (min_le_right _ _).trans (min_le_right _ _)
  have d1 := mul_le_mul_of_nonneg_right hu h1
  have d2 := mul_le_mul_of_nonneg_right hv h2
  have d3 := mul_le_mul_of_nonneg_right hw h3
  change g * _ ≤ _
  unfold diagonalExponent
  nlinarith only [d1,d2,d3]

end PaperI.QSamplingExponent
