import FGrade

/-! II1477. The same comparison on the highest weight coefficients works for
all five gradings. A coefficient can vary in lower weight, must agree in equal
weight, and must vanish in both substitutions in higher weight. -/
noncomputable section
open PaperI MvPolynomial
open PaperII.FChart (Poly TopPair)
namespace PaperII.Finite78

structure Weight where
  x : ℕ
  y : ℕ
  z : ℕ

namespace Weight
def degree (w : Weight) (e : Fin 3 →₀ ℕ) : ℕ := e 0*w.x + e 1*w.y + e 2*w.z

theorem degree_add (w : Weight) (e f : Fin 3 →₀ ℕ) :
    w.degree (e+f) = w.degree e + w.degree f := by
  simp only [degree,Finsupp.add_apply,add_mul]
  omega

def Agree (w : Weight) (n : ℕ) (p q : Poly) : Prop :=
  ∀ e : Fin 3 →₀ ℕ, TopPair n (w.degree e) (coeff e p) (coeff e q)

namespace Agree
variable {w : Weight} {n k : ℕ} {p q r s : Poly}

theorem add (h : w.Agree n p q) (g : w.Agree n r s) : w.Agree n (p+r) (q+s) := by
  intro e he
  rw [coeff_add,coeff_add]
  exact ⟨congrArg₂ (· + ·) (h e he).1 (g e he).1,
    fun hi => by rw [(h e he).2 hi,(g e he).2 hi,add_zero]⟩

theorem mul (h : w.Agree n p q) (g : w.Agree k r s) : w.Agree (n+k) (p*r) (q*s) := by
  intro e he
  rw [coeff_mul,coeff_mul]
  have aux (v : (Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ)) (hv : v ∈ Finset.antidiagonal e) :
      TopPair (n+k) (w.degree e) (coeff v.1 p * coeff v.2 r) (coeff v.1 q * coeff v.2 s) := by
    rw [← Finset.mem_antidiagonal.mp hv, degree_add]
    exact (h v.1).mul (g v.2)
  exact ⟨Finset.sum_congr rfl (fun v hv => (aux v hv he).1),
    fun hi => Finset.sum_eq_zero (fun v hv => (aux v hv he).2 hi)⟩

theorem pow (h : w.Agree n p q) (a : ℕ) : w.Agree (a*n) (p^a) (q^a) := by
  induction a with
  | zero =>
    rw [zero_mul,pow_zero,pow_zero]
    intro e _
    refine ⟨rfl,fun he => ?_⟩
    rw [coeff_one,if_neg]
    rintro rfl
    simp [degree] at he
  | succ a ih =>
    rw [Nat.succ_mul,pow_succ,pow_succ]
    exact ih.mul h

theorem variable_term (i : Fin 3) (hi : w.degree (Finsupp.single i 1) = n) :
    w.Agree n (X i) (X i) := by
  intro e _
  refine ⟨rfl,fun he => ?_⟩
  rw [coeff_X',if_neg]
  rintro rfl
  exact (not_lt.mpr hi.le) he

theorem shear {a b : ℝ} (i : Fin 3)
    (h : TopPair n (w.degree (Finsupp.single i 1)) a b) : w.Agree n (C a * X i) (C b * X i) := by
  intro e
  rw [coeff_C_mul,coeff_C_mul,coeff_X']
  split
  · next h' => subst e; rw [mul_one,mul_one]; exact h
  · rw [mul_zero,mul_zero]
    exact fun _ => ⟨rfl,fun _ => rfl⟩

theorem shift {a b : ℝ} (h : TopPair n 0 a b) : w.Agree n (C a) (C b) := by
  intro e
  rw [coeff_C,coeff_C]
  split
  · next h' => subst e; simpa [degree] using h
  · exact fun _ => ⟨rfl,fun _ => rfl⟩

#print axioms add
#print axioms mul
#print axioms pow
#print axioms variable_term
#print axioms shear
#print axioms shift
end Agree

def Compatible (w : Weight) (g h : Fin 6 → ℝ) : Prop :=
  TopPair w.x w.y (g 0) (h 0) ∧ TopPair w.x w.z (g 1) (h 1) ∧
  TopPair w.x 0 (g 2) (h 2) ∧ TopPair w.y w.z (g 3) (h 3) ∧
  TopPair w.y 0 (g 4) (h 4) ∧ TopPair w.z 0 (g 5) (h 5)

theorem entry {w : Weight} {k : ℕ} (g h : Fin 6 → ℝ) (hg : w.Compatible g h)
    (ν μ : MonomialIndex k) :
    TopPair (w.degree (monomialExponent μ)) (w.degree (monomialExponent ν))
      (SamplingScaling.entry k (SamplingScaling.sourceShift g) (SamplingScaling.sourceLinear g) ν μ)
      (SamplingScaling.entry k (SamplingScaling.sourceShift h) (SamplingScaling.sourceLinear h) ν μ) := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := hg
  have hx : w.Agree w.x (X 0+C (g 0)*X 1+C (g 1)*X 2+C (g 2))
      (X 0+C (h 0)*X 1+C (h 1)*X 2+C (h 2)) := by
    apply Agree.add _ (Agree.shift hc)
    apply Agree.add _ (Agree.shear 2 (by simpa [degree] using hb))
    apply Agree.add _ (Agree.shear 1 (by simpa [degree] using ha))
    exact Agree.variable_term 0 (by simp [degree])
  have hy : w.Agree w.y (X 1+C (g 3)*X 2+C (g 4)) (X 1+C (h 3)*X 2+C (h 4)) := by
    apply Agree.add _ (Agree.shift he)
    apply Agree.add _ (Agree.shear 2 (by simpa [degree] using hd))
    exact Agree.variable_term 1 (by simp [degree])
  have hz : w.Agree w.z (X 2+C (g 5)) (X 2+C (h 5)) :=
    (Agree.variable_term 2 (by simp [degree])).add (Agree.shift hf)
  have hp := ((hx.pow (μ.val 0).val).mul (hy.pow (μ.val 1).val)).mul (hz.pow (μ.val 2).val)
  rw [SamplingScaling.source_entry_literal, SamplingScaling.source_entry_literal]
  exact hp (monomialExponent ν)

#print axioms degree_add
#print axioms entry
end Weight
end PaperII.Finite78
