import DSampleData

/-! II902 and Supplement 871. Compare coefficients at the indicated
output y-degree. Terms above that degree vanish. In a determinant term,
matching total degrees then force equality in every occupied entry. -/
noncomputable section
open PaperI MvPolynomial
namespace PaperII.FChart

def TopPair (n m : ℕ) (a b : ℝ) : Prop :=
  n ≤ m → a = b ∧ (n < m → a = 0)

theorem TopPair.mul {n m k l : ℕ} {a b c d : ℝ} (h : TopPair n m a b)
    (g : TopPair k l c d) : TopPair (n+k) (m+l) (a*c) (b*d) := by
  intro hle
  rcases lt_or_ge n m with hn|hn
  · obtain ⟨he,hz⟩ := h hn.le
    rw [← he,hz hn,zero_mul,zero_mul]
    exact ⟨rfl,fun _ => rfl⟩
  rcases lt_or_ge k l with hk|hk
  · obtain ⟨he,hz⟩ := g hk.le
    rw [← he,hz hk,mul_zero,mul_zero]
    exact ⟨rfl,fun _ => rfl⟩
  exact ⟨congrArg₂ (· * ·) (h (by omega)).1 (g (by omega)).1, fun _ => by omega⟩

abbrev Poly := MvPolynomial (Fin 3) ℝ

def Agree (n : ℕ) (p q : Poly) : Prop :=
  ∀ e : Fin 3 →₀ ℕ, TopPair n (e 1) (coeff e p) (coeff e q)

namespace Agree
variable {n k : ℕ} {p q r s : Poly}

theorem add (h : Agree n p q) (g : Agree n r s) : Agree n (p+r) (q+s) := by
  intro e he
  rw [coeff_add,coeff_add]
  exact ⟨congrArg₂ (· + ·) (h e he).1 (g e he).1,
    fun hi => by rw [(h e he).2 hi,(g e he).2 hi,add_zero]⟩

theorem mul (h : Agree n p q) (g : Agree k r s) : Agree (n+k) (p*r) (q*s) := by
  intro e he
  rw [coeff_mul,coeff_mul]
  have aux (v : (Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ)) (hv : v ∈ Finset.antidiagonal e) :
      TopPair (n+k) (e 1) (coeff v.1 p * coeff v.2 r) (coeff v.1 q * coeff v.2 s) := by
    rw [← Finset.mem_antidiagonal.mp hv, Finsupp.add_apply]
    exact (h v.1).mul (g v.2)
  exact ⟨Finset.sum_congr rfl (fun v hv => (aux v hv he).1),
    fun hi => Finset.sum_eq_zero (fun v hv => (aux v hv he).2 hi)⟩

theorem pow (h : Agree n p q) (a : ℕ) : Agree (a*n) (p^a) (q^a) := by
  induction a with
  | zero =>
    rw [zero_mul,pow_zero,pow_zero]
    intro e _
    refine ⟨rfl,fun he => ?_⟩
    rw [coeff_one,if_neg]
    rintro rfl
    exact (Nat.lt_irrefl 0) he
  | succ a ih =>
    rw [Nat.succ_mul,pow_succ,pow_succ]
    exact ih.mul h

theorem variable_term (i : Fin 3) (hi : (Finsupp.single i 1 : Fin 3 →₀ ℕ) 1 ≤ n) :
    Agree n (X i) (X i) := by
  intro e _
  refine ⟨rfl,fun he => ?_⟩
  rw [coeff_X',if_neg]
  rintro rfl
  exact (not_lt.mpr hi) he

theorem scalar (x : ℝ) : Agree n (C x) (C x) := by
  intro e _
  refine ⟨rfl,fun he => ?_⟩
  rw [coeff_C,if_neg]
  rintro rfl
  exact (Nat.not_lt_zero n) he

theorem shift (x y : ℝ) : Agree 1 (C x) (C y) := by
  intro e he
  have hn : (0 : Fin 3 →₀ ℕ) ≠ e := by
    rintro rfl
    exact (Nat.not_succ_le_zero 0) he
  rw [coeff_C,coeff_C,if_neg hn,if_neg hn]
  exact ⟨rfl,fun _ => rfl⟩

theorem low (x y : ℝ) : Agree 1 (C x * X 2) (C y * X 2) :=
  (shift x y).mul (variable_term 2 (n := 0) (by simp))

theorem firstM (g g' : Fin 6 → ℝ) (ha : g 0 = g' 0) :
    Agree 1 (X 0+C (g 0)*X 1+C (g 1)*X 2+C (g 2)) (X 0+C (g' 0)*X 1+C (g' 1)*X 2+C (g' 2)) := by
  rw [ha]
  have h : Agree 1 (C (g' 0)*X 1) (C (g' 0)*X 1) :=
    (scalar (n := 0) _).mul (variable_term 1 (n := 1) (by simp))
  exact (((variable_term 0 (by simp)).add h).add (low _ _)).add (shift _ _)

theorem firstP (g g' : Fin 6 → ℝ) (ha : g 0 = 0) (ha' : g' 0 = 0)
    (hb : g 1 = g' 1) (hc : g 2 = g' 2) :
    Agree 0 (X 0+C (g 0)*X 1+C (g 1)*X 2+C (g 2)) (X 0+C (g' 0)*X 1+C (g' 1)*X 2+C (g' 2)) := by
  simp only [ha,ha',hb,hc,map_zero,zero_mul,add_zero]
  have h : Agree 0 (C (g' 1)*X 2) (C (g' 1)*X 2) :=
    (scalar (n := 0) _).mul (variable_term 2 (n := 0) (by simp))
  exact ((variable_term 0 (by simp)).add h).add (scalar _)

theorem affine (g g' : Fin 6 → ℝ) (hf : g 5 = g' 5)
    (h : Agree n (X 0+C (g 0)*X 1+C (g 1)*X 2+C (g 2))
      (X 0+C (g' 0)*X 1+C (g' 1)*X 2+C (g' 2))) (ν μ : MonomialIndex 4) :
    TopPair ((μ.val 0).val*n+(μ.val 1).val) (ν.val 1).val
      (SamplingScaling.entry 4 (SamplingScaling.sourceShift g) (SamplingScaling.sourceLinear g) ν μ)
      (SamplingScaling.entry 4 (SamplingScaling.sourceShift g') (SamplingScaling.sourceLinear g') ν μ) := by
  have hy : Agree 1 (X 1+C (g 3)*X 2+C (g 4)) (X 1+C (g' 3)*X 2+C (g' 4)) :=
    ((variable_term 1 (by simp)).add (low _ _)).add (shift _ _)
  have hz : Agree 0 (X 2+C (g 5)) (X 2+C (g' 5)) := by
    rw [hf]
    exact (variable_term 2 (by simp)).add (scalar _)
  have he := ((h.pow (μ.val 0).val).mul (hy.pow (μ.val 1).val)).mul (hz.pow (μ.val 2).val)
  rw [mul_one,mul_zero,add_zero] at he
  rw [SamplingScaling.source_entry_literal, SamplingScaling.source_entry_literal]
  exact he (monomialExponent ν)

end Agree

theorem det_top {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ)
    (a b : Fin N → ℕ) (h : ∑ i, a i = ∑ i, b i)
    (he : ∀ i j, TopPair (a j) (b i) (A i j) (B i j)) : A.det = B.det := by
  rw [Matrix.det_apply, Matrix.det_apply]
  refine Finset.sum_congr rfl ?_
  intro σ _
  have hx : ∏ j, A (σ j) j = ∏ j, B (σ j) j := by
    by_cases hi : ∃ j, a j < b (σ j)
    · obtain ⟨j,hj⟩ := hi
      obtain ⟨h₁,h₂⟩ := he (σ j) j hj.le
      rw [Finset.prod_eq_zero (f := fun k => A (σ k) k) (Finset.mem_univ j) (h₂ hj),
          Finset.prod_eq_zero (f := fun k => B (σ k) k) (Finset.mem_univ j) (h₁.symm.trans (h₂ hj))]
    push_neg at hi
    apply Finset.prod_congr rfl
    intro j _
    refine (he (σ j) j (le_of_not_gt ?_)).1
    intro hj
    have hlt : ∑ i, b (σ i) < ∑ i, a i :=
      Finset.sum_lt_sum (fun i _ => hi i) ⟨j,Finset.mem_univ _,hj⟩
    rw [Equiv.sum_comp σ b,h] at hlt
    exact (lt_irrefl _) hlt
  rw [hx]

#print axioms TopPair.mul
#print axioms Agree.add
#print axioms Agree.mul
#print axioms Agree.pow
#print axioms Agree.variable_term
#print axioms Agree.scalar
#print axioms Agree.shift
#print axioms Agree.low
#print axioms Agree.firstM
#print axioms Agree.firstP
#print axioms Agree.affine
#print axioms det_top
end PaperII.FChart
