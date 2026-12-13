import PaperILean.StrongAtlasGradedMatrix
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

noncomputable section

namespace PaperI.StrongAtlas

open MvPolynomial

variable {σ : Type}

/-- A lower weight bound asserts exact vanishing of all lower coefficients. -/
def WeightAtLeast (w : σ → ℕ) (m : ℕ) (P : MvPolynomial σ ℝ) : Prop :=
  ∀ e, Finsupp.weight w e < m → coeff e P = 0

theorem weightAtLeast_mono {w : σ → ℕ} {m n : ℕ} {P : MvPolynomial σ ℝ}
    (hp : WeightAtLeast w n P) (hm : m ≤ n) : WeightAtLeast w m P :=
  fun e he => hp e (he.trans_le hm)

theorem weightAtLeast_add {w : σ → ℕ} {m : ℕ} {P Q : MvPolynomial σ ℝ}
    (hp : WeightAtLeast w m P) (hq : WeightAtLeast w m Q) : WeightAtLeast w m (P+Q) := by
  intro e he
  rw [coeff_add,hp e he,hq e he,add_zero]

theorem weightAtLeast_sub {w : σ → ℕ} {m : ℕ} {P Q : MvPolynomial σ ℝ}
    (hp : WeightAtLeast w m P) (hq : WeightAtLeast w m Q) : WeightAtLeast w m (P-Q) := by
  intro e he
  rw [coeff_sub,hp e he,hq e he,sub_zero]

theorem weightAtLeast_mul {w : σ → ℕ} {m n : ℕ} {P Q : MvPolynomial σ ℝ}
    (hp : WeightAtLeast w m P) (hq : WeightAtLeast w n Q) :
    WeightAtLeast w (m+n) (P*Q) := by
  intro e he
  classical
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  have hij' : ij.1+ij.2 = e := Finset.mem_antidiagonal.mp hij
  have hw : Finsupp.weight w ij.1 + Finsupp.weight w ij.2 = Finsupp.weight w e := by
    rw [← map_add,hij']
  by_cases h : Finsupp.weight w ij.1 < m
  · rw [hp ij.1 h,zero_mul]
  · have h' : Finsupp.weight w ij.2 < n := by omega
    rw [hq ij.2 h',mul_zero]

theorem weightAtLeast_pow {w : σ → ℕ} {m : ℕ} {P : MvPolynomial σ ℝ}
    (hp : WeightAtLeast w m P) (k : ℕ) : WeightAtLeast w (m*k) (P^k) := by
  induction k with
  | zero => intro _ h; omega
  | succ k ih =>
    rw [pow_succ,Nat.mul_succ]
    exact weightAtLeast_mul ih hp

theorem weightAtLeast_pow_sub_pow {w : σ → ℕ} {m : ℕ} {P Q : MvPolynomial σ ℝ}
    (hp : WeightAtLeast w m P) (hq : WeightAtLeast w m Q)
    (hd : WeightAtLeast w (m+1) (P-Q)) (k : ℕ) :
    WeightAtLeast w (m*k+1) (P^k-Q^k) := by
  induction k with
  | zero =>
    intro e _
    simp
  | succ k ih =>
    rw [pow_succ,pow_succ,show P^k*P-Q^k*Q = (P^k-Q^k)*P + Q^k*(P-Q) by ring]
    apply weightAtLeast_add
    · simpa only [Nat.mul_succ,Nat.add_right_comm] using weightAtLeast_mul ih hp
    · simpa only [Nat.mul_succ,Nat.add_assoc] using weightAtLeast_mul (weightAtLeast_pow hq k) hd

theorem weightAtLeast_monomial {w : σ → ℕ} (e : σ →₀ ℕ) (a : ℝ) :
    WeightAtLeast w (Finsupp.weight w e) (monomial e a) := by
  intro d hd
  classical
  have hne : e ≠ d := fun he => (lt_irrefl _) (he ▸ hd)
  rw [coeff_monomial,if_neg hne]

theorem weightAtLeast_coeff_eq {w : σ → ℕ} {m : ℕ} {P Q : MvPolynomial σ ℝ}
    (h : WeightAtLeast w (m+1) (P-Q)) {e : σ →₀ ℕ} (he : Finsupp.weight w e = m) :
    coeff e P = coeff e Q := by
  have h' := h e (he.symm ▸ Nat.lt_succ_self m)
  rw [coeff_sub,sub_eq_zero] at h'
  exact h'

end PaperI.StrongAtlas
