import FGrade
import AData

/-! The degree here is z degree for Pa and x plus z degree for Me.
An unchanged top part suffices for matching determinants. -/
noncomputable section
open PaperI MvPolynomial
open PaperII.FChart (TopPair Poly det_top)
namespace PaperII.AChart

def grade (b : ℕ) (e : Fin 3 →₀ ℕ) : ℕ := e 0*b + e 2

theorem grade_add (b : ℕ) (e f : Fin 3 →₀ ℕ) : grade b (e+f) = grade b e + grade b f := by
  simp only [grade,Finsupp.add_apply,add_mul]
  omega

def Agree (b n : ℕ) (p q : Poly) : Prop :=
  ∀ e : Fin 3 →₀ ℕ, TopPair n (grade b e) (coeff e p) (coeff e q)

namespace Agree
variable {b n k : ℕ} {p q r s : Poly}

theorem add (h : Agree b n p q) (g : Agree b n r s) : Agree b n (p+r) (q+s) := by
  intro e he
  rw [coeff_add,coeff_add]
  exact ⟨congrArg₂ (· + ·) (h e he).1 (g e he).1,
    fun hi => by rw [(h e he).2 hi,(g e he).2 hi,add_zero]⟩

theorem mul (h : Agree b n p q) (g : Agree b k r s) : Agree b (n+k) (p*r) (q*s) := by
  intro e he
  rw [coeff_mul,coeff_mul]
  have aux (v : (Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ)) (hv : v ∈ Finset.antidiagonal e) :
      TopPair (n+k) (grade b e) (coeff v.1 p * coeff v.2 r) (coeff v.1 q * coeff v.2 s) := by
    rw [← Finset.mem_antidiagonal.mp hv, grade_add]
    exact (h v.1).mul (g v.2)
  exact ⟨Finset.sum_congr rfl (fun v hv => (aux v hv he).1),
    fun hi => Finset.sum_eq_zero (fun v hv => (aux v hv he).2 hi)⟩

theorem pow (h : Agree b n p q) (a : ℕ) : Agree b (a*n) (p^a) (q^a) := by
  induction a with
  | zero =>
    rw [zero_mul,pow_zero,pow_zero]
    intro e _
    refine ⟨rfl,fun he => ?_⟩
    rw [coeff_one,if_neg]
    rintro rfl
    simp [grade] at he
  | succ a ih =>
    rw [Nat.succ_mul,pow_succ,pow_succ]
    exact ih.mul h

theorem variable_term (i : Fin 3) (hi : grade b (Finsupp.single i 1) ≤ n) :
    Agree b n (X i) (X i) := by
  intro e _
  refine ⟨rfl,fun he => ?_⟩
  rw [coeff_X',if_neg]
  rintro rfl
  exact (not_lt.mpr hi) he

theorem scalar (x : ℝ) : Agree b n (C x) (C x) := by
  intro e _
  refine ⟨rfl,fun he => ?_⟩
  rw [coeff_C,if_neg]
  rintro rfl
  simp [grade] at he

theorem shift (x y : ℝ) : Agree b 1 (C x) (C y) := by
  intro e he
  have hn : (0 : Fin 3 →₀ ℕ) ≠ e := by
    rintro rfl
    simp [grade] at he
  rw [coeff_C,coeff_C,if_neg hn,if_neg hn]
  exact ⟨rfl,fun _ => rfl⟩


theorem parab (g g' : Fin 6 → ℝ) (hb : g 1 = 0) (hb' : g' 1 = 0)
    (ha : g 0 = g' 0) (hc : g 2 = g' 2) :
    Agree 0 0 (X 0+C (g 0)*X 1+C (g 1)*X 2+C (g 2))
      (X 0+C (g' 0)*X 1+C (g' 1)*X 2+C (g' 2)) := by
  simp only [hb,hb',ha,hc,map_zero,zero_mul,add_zero]
  have h : Agree 0 0 (C (g' 0)*X 1) (C (g' 0)*X 1) :=
    (scalar (n := 0) _).mul (variable_term 1 (n := 0) (by simp [grade]))
  exact ((variable_term 0 (by simp [grade])).add h).add (scalar _)

theorem mixed (g g' : Fin 6 → ℝ) (hb : g 1 = g' 1) :
    Agree 1 1 (X 0+C (g 0)*X 1+C (g 1)*X 2+C (g 2))
      (X 0+C (g' 0)*X 1+C (g' 1)*X 2+C (g' 2)) := by
  rw [hb]
  have x : Agree 1 1 (C (g 0)*X 1) (C (g' 0)*X 1) :=
    (shift _ _).mul (variable_term 1 (n := 0) (by simp [grade]))
  have z : Agree 1 1 (C (g' 1)*X 2) (C (g' 1)*X 2) :=
    (scalar (n := 0) _).mul (variable_term 2 (n := 1) (by simp [grade]))
  exact (((variable_term 0 (by simp [grade])).add x).add z).add (shift _ _)

theorem affine (g g' : Fin 6 → ℝ) (hd : g 3 = 0) (hd' : g' 3 = 0) (he : g 4 = g' 4)
    (h : Agree b b (X 0+C (g 0)*X 1+C (g 1)*X 2+C (g 2))
      (X 0+C (g' 0)*X 1+C (g' 1)*X 2+C (g' 2))) (ν μ : MonomialIndex 4) :
    TopPair ((μ.val 0).val*b+(μ.val 2).val) ((ν.val 0).val*b+(ν.val 2).val)
      (SamplingScaling.entry 4 (SamplingScaling.sourceShift g) (SamplingScaling.sourceLinear g) ν μ)
      (SamplingScaling.entry 4 (SamplingScaling.sourceShift g') (SamplingScaling.sourceLinear g') ν μ) := by
  have hy : Agree b 0 (X 1+C (g 3)*X 2+C (g 4)) (X 1+C (g' 3)*X 2+C (g' 4)) := by
    simp only [hd,hd',he,map_zero,zero_mul,add_zero]
    exact (variable_term 1 (by simp [grade])).add (scalar _)
  have hz : Agree b 1 (X 2+C (g 5)) (X 2+C (g' 5)) :=
    (variable_term 2 (by simp [grade])).add (shift _ _)
  have hp := ((h.pow (μ.val 0).val).mul (hy.pow (μ.val 1).val)).mul (hz.pow (μ.val 2).val)
  rw [mul_one,mul_zero,add_zero] at hp
  rw [SamplingScaling.source_entry_literal, SamplingScaling.source_entry_literal]
  exact hp (monomialExponent ν)

end Agree
#print axioms grade_add
#print axioms Agree.add
#print axioms Agree.mul
#print axioms Agree.pow
#print axioms Agree.variable_term
#print axioms Agree.scalar
#print axioms Agree.shift
#print axioms Agree.parab
#print axioms Agree.mixed
#print axioms Agree.affine
end PaperII.AChart
