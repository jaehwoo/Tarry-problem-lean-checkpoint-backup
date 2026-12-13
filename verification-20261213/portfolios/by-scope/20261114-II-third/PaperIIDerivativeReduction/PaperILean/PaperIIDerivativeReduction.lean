import PaperILean.DirectionalCoefficientBounds
import PaperILean.PaperIIQuarticConnection
import PaperILean.OriginalNormalImplicitFunction
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Tactic

/-! Paper II II3584–3589: the derivative phase of a conditioned cubic-normal sextic. -/

open Filter
open scoped Topology BigOperators ContDiff

noncomputable section
namespace PaperII.DerivativeReduction

open PaperI MvPolynomial
open PaperII.QuarticConnection (Plane graphLift)
abbrev Poly := MvPolynomial (Fin 3) ℝ

private def exp3 (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

private lemma exp3_eq {a b c a' b' c' : ℕ} :
    exp3 a b c = exp3 a' b' c' ↔ a=a' ∧ b=b' ∧ c=c' := by
  constructor
  · intro h
    exact ⟨by simpa [exp3] using congrArg (fun e : Fin 3 →₀ ℕ => e 0) h,
      by simpa [exp3] using congrArg (fun e : Fin 3 →₀ ℕ => e 1) h,
      by simpa [exp3] using congrArg (fun e : Fin 3 →₀ ℕ => e 2) h⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

/-- The full quadratic graph includes its constant and both first derivatives. -/
def quadraticGraph (q₀ u v r s t : ℝ) : Poly :=
  C q₀ + monomial (exp3 0 1 0) u + monomial (exp3 0 0 1) v +
  monomial (exp3 0 2 0) (r/2) + monomial (exp3 0 1 1) s +
  monomial (exp3 0 0 2) (t/2)

/-- The source cubic-normal model retains the linear normal row. -/
def cubicNormalModel (a b c q₀ u v r s t ℓ₁ ℓ₂ : ℝ) : Poly :=
  let q := X 0 - quadraticGraph q₀ u v r s t
  C a * q^3 + C b * q^2 + C c * q + C ℓ₁ * X 1 + C ℓ₂ * X 2

def shiftedSquareModel (a b q₀ u v r s t : ℝ) : Poly :=
  C (3*a) * (X 0 - quadraticGraph (q₀-b/(3*a)) u v r s t)^2

private theorem q_dx (q₀ u v r s t : ℝ) :
    pderiv 0 (quadraticGraph q₀ u v r s t) = 0 := by
  simp [quadraticGraph, pderiv_monomial, exp3, Finsupp.single_apply]

private theorem monomial_partial (a b c : ℕ) (x : ℝ) (i : Fin 3) :
    pderiv i (monomial (exp3 a b c) x) =
      monomial ((exp3 a b c) - Finsupp.single i 1) (x * exp3 a b c i) :=
  pderiv_monomial

theorem q_dy (q₀ u v r s t : ℝ) :
    pderiv 1 (quadraticGraph q₀ u v r s t) = C u + C r * X 1 + C s * X 2 := by
  have hu : exp3 0 1 0 - Finsupp.single 1 1 = 0 := by ext i; fin_cases i <;> simp [exp3]
  have hr : exp3 0 2 0 - Finsupp.single 1 1 = Finsupp.single 1 1 := by ext i; fin_cases i <;> simp [exp3]
  have hs : exp3 0 1 1 - Finsupp.single 1 1 = Finsupp.single 2 1 := by ext i; fin_cases i <;> simp [exp3]
  simp only [quadraticGraph,map_add,pderiv_C,monomial_partial,hu,hr,hs]
  have hm (a b c : ℕ) : exp3 a b c 1 = b := by simp [exp3]
  simp only [hm,Nat.cast_one,mul_one,Nat.cast_zero,mul_zero,map_zero,zero_add,add_zero,
    Nat.cast_ofNat,← C_apply]
  rw [show r / 2 * 2 = r by ring]
  exact congrArg₂ (fun (A B : Poly) => C u + A + B)
    (by rw [X,C_mul_monomial,mul_one]) (by rw [X,C_mul_monomial,mul_one])

theorem q_dz (q₀ u v r s t : ℝ) :
    pderiv 2 (quadraticGraph q₀ u v r s t) = C v + C s * X 1 + C t * X 2 := by
  have hu : exp3 0 0 1 - Finsupp.single 2 1 = 0 := by ext i; fin_cases i <;> simp [exp3]
  have ht : exp3 0 0 2 - Finsupp.single 2 1 = Finsupp.single 2 1 := by ext i; fin_cases i <;> simp [exp3]
  have hs : exp3 0 1 1 - Finsupp.single 2 1 = Finsupp.single 1 1 := by ext i; fin_cases i <;> simp [exp3]
  simp only [quadraticGraph,map_add,pderiv_C,monomial_partial,hu,ht,hs]
  have hm (a b c : ℕ) : exp3 a b c 2 = c := by simp [exp3]
  simp only [hm,Nat.cast_one,mul_one,Nat.cast_zero,mul_zero,map_zero,zero_add,add_zero,
    Nat.cast_ofNat,← C_apply]
  rw [show t / 2 * 2 = t by ring]
  exact congrArg₂ (fun (A B : Poly) => C v + A + B)
    (by rw [X,C_mul_monomial,mul_one]) (by rw [X,C_mul_monomial,mul_one])

private theorem q_shift (q₀ u v r s t m : ℝ) :
    quadraticGraph (q₀-m) u v r s t =
      quadraticGraph q₀ u v r s t - C m := by
  simp only [quadraticGraph,map_sub]
  ring

theorem model_first_normal_derivative (a b c q₀ u v r s t ℓ₁ ℓ₂ : ℝ)
    (ha : a ≠ 0) :
    pderiv 0 (cubicNormalModel a b c q₀ u v r s t ℓ₁ ℓ₂) =
      shiftedSquareModel a b q₀ u v r s t + C (c-b^2/(3*a)) := by
  have h₁ : (3*a)*(b/(3*a))=b := by field_simp
  have h₂ : (3*a)*(b/(3*a))^2=b^2/(3*a) := by
    calc
      _ = ((3*a)*(b/(3*a)))*(b/(3*a)) := by ring
      _ = _ := by rw [h₁]; ring
  simp only [cubicNormalModel,shiftedSquareModel,map_add,pderiv_C_mul,pderiv_pow]
  simp only [map_sub,pderiv_X_self,q_dx,sub_zero,smul_eq_mul,mul_one]
  rw [pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
    pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0)]
  simp only [mul_zero,add_zero,q_shift]
  have hm : C (3*a) * C (b/(3*a)) = (C b : Poly) := by rw [← map_mul,h₁]
  have hm' : C (3*a) * (C (b/(3*a)) : Poly)^2 = C (b^2/(3*a)) := by
    rw [← map_pow,← map_mul,h₂]
  have h3 : C a * (3 : Poly) = C (3*a) := by
    calc
      _ = C a * C (3 : ℝ) := by
        norm_cast
      _ = _ := by rw [← map_mul]; congr 1; ring
  simp only [show (3-1 : ℕ) = 2 by decide,show (2-1 : ℕ) = 1 by decide,pow_one,
    Nat.cast_ofNat]
  have h3' : C a * (3 * (X 0 - quadraticGraph q₀ u v r s t)^2) =
      C (3*a) * (X 0 - quadraticGraph q₀ u v r s t)^2 := by
    rw [← mul_assoc,h3]
  rw [h3']
  generalize hQ : X 0 - quadraticGraph q₀ u v r s t = Q
  have e : X (0 : Fin 3) - (quadraticGraph q₀ u v r s t - C (b / (3 * a))) =
      Q + C (b/(3*a)) := by rw [← hQ]; ring
  rw [e]
  linear_combination -hm' - 2*Q*hm

private theorem square_normal (a b q₀ u v r s t : ℝ) :
    pderiv 0 (shiftedSquareModel a b q₀ u v r s t) =
      C (6*a) * (X 0 - quadraticGraph (q₀-b/(3*a)) u v r s t) := by
  simp only [shiftedSquareModel,pderiv_C_mul,pderiv_pow,map_sub,pderiv_X_self,q_dx,sub_zero,
    show (2-1:ℕ)=1 by decide,pow_one,mul_one,Nat.cast_ofNat]
  have h : (2 : Poly) * C (3*a) = C (6*a) := by
    calc
      _ = C (2 : ℝ) * C (3*a) := by
        norm_cast
      _ = _ := by rw [← map_mul]; congr 1; ring
  linear_combination (X 0 - quadraticGraph (q₀-b/(3*a)) u v r s t) * h

private theorem model_pivot (a b q₀ u v r s t : ℝ) :
    pderiv 0 (pderiv 0 (shiftedSquareModel a b q₀ u v r s t)) = C (6*a) := by
  rw [square_normal]
  simp [pderiv_C_mul,q_dx]

private theorem no_x_monomial (e : Fin 3 →₀ ℕ) (h : e 0 = 0) (c : ℝ) :
    (monomial e c : Poly).degreeOf 0 = 0 := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [degreeOf_monomial_eq _ _ hc,h]

private theorem q_no_x (q₀ u v r s t : ℝ) :
    (quadraticGraph q₀ u v r s t).degreeOf 0 = 0 := by
  unfold quadraticGraph
  apply Nat.eq_zero_of_le_zero
  iterate 5 first | apply (degreeOf_add_le _ _ _).trans; apply max_le
  all_goals first | exact (degreeOf_C _ _).le | exact (no_x_monomial _ (by simp [exp3]) _).le

private theorem coefficient_xfree (P : Poly) {e : Fin 3 →₀ ℕ}
    (hP : P.degreeOf 0 = 0) (he : 0 < e 0) : coeff e P = 0 := by
  by_contra hn
  have hm := MvPolynomial.mem_support_iff.mpr hn
  have h := monomial_le_degreeOf 0 hm
  omega

private theorem linear_factor (h : PhysicalSpace) (a u v r s t : ℝ) :
    let A := h 0-u*h 1-v*h 2
    let Y := -(r*h 1+s*h 2)
    let Z := -(s*h 1+t*h 2)
    ∀ b q₀, directionalPolynomialPartial h (shiftedSquareModel a b q₀ u v r s t) =
      C (6*a) * (X 0 - quadraticGraph (q₀-b/(3*a)) u v r s t) *
        (C A + C Y * X 1 + C Z * X 2) := by
  dsimp only
  intro b q₀
  let m := q₀-b/(3*a)
  let q : Poly := X 0 - quadraticGraph m u v r s t
  have hx : pderiv 0 q = 1 := by simp [q,q_dx]
  have hy : pderiv 1 q = -(C u + C r * X 1 + C s * X 2) := by
    simp [q,q_dy,show (0 : Fin 3) ≠ 1 by decide]
  have hz : pderiv 2 q = -(C v + C s * X 1 + C t * X 2) := by
    simp [q,q_dz,show (0 : Fin 3) ≠ 2 by decide]
  have h6 : C (6*a) = 2 * (C (3*a) : Poly) := by
    calc
      _ = C (2 * (3*a)) := by congr 1; ring
      _ = _ := by rw [map_mul]; norm_cast
  change directionalPolynomialPartial h (C (3*a) * q^2) = C (6*a)*q*_
  simp only [directionalPolynomialPartial, Fin.sum_univ_three,pderiv_C_mul,pderiv_pow,
    hx,hy,hz,MvPolynomial.smul_eq_C_mul,show (2-1:ℕ)=1 by decide,pow_one,
    mul_one,Nat.cast_ofNat,h6]
  simp only [map_sub,map_neg,map_add,map_mul]
  ring

private theorem linear_factor_coeff (h : PhysicalSpace) (a b q₀ u v r s t : ℝ) :
    let J := directionalPolynomialPartial h (shiftedSquareModel a b q₀ u v r s t)
    coeff (exp3 1 0 0) J = 6*a*(h 0-u*h 1-v*h 2) ∧
    coeff (exp3 1 1 0) J = -(6*a*(r*h 1+s*h 2)) ∧
    coeff (exp3 1 0 1) J = -(6*a*(s*h 1+t*h 2)) := by
  dsimp only
  rw [linear_factor h a u v r s t b q₀]
  let Q := quadraticGraph (q₀-b/(3*a)) u v r s t
  let L : Poly := C (h 0-u*h 1-v*h 2) +
    C (-(r*h 1+s*h 2))*X 1 + C (-(s*h 1+t*h 2))*X 2
  have hterm (v : ℝ) (i : Fin 3) (hi : (0 : Fin 3) ≠ i) :
      (C v * X i : Poly).degreeOf 0 ≤ 0 :=
    (degreeOf_C_mul_le _ _ _).trans (by simp [degreeOf_X,hi])
  have hL : L.degreeOf 0 = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact (degreeOf_add_le _ _ _).trans (max_le
      ((degreeOf_add_le _ _ _).trans (max_le (degreeOf_C _ _).le (hterm _ 1 (by decide))))
      (hterm _ 2 (by decide)))
  have hQL : (Q*L).degreeOf 0 = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact (degreeOf_mul_le _ _ _).trans (by rw [q_no_x,hL])
  have split : C (6*a)*(X 0-Q)*L = C (6*a)*(X 0*L-Q*L) := by ring
  change coeff _ (C (6*a)*(X 0-Q)*L) = _ ∧ coeff _ (C (6*a)*(X 0-Q)*L) = _ ∧
    coeff _ (C (6*a)*(X 0-Q)*L) = _
  simp only [split, coeff_C_mul, coeff_sub, coefficient_xfree _ hQL (by simp [exp3] : 0 < exp3 1 0 0 0),
    coefficient_xfree _ hQL (by simp [exp3] : 0 < exp3 1 1 0 0),
    coefficient_xfree _ hQL (by simp [exp3] : 0 < exp3 1 0 1 0),sub_zero]
  have h0 : exp3 1 0 0 = 0 + Finsupp.single 0 1 := by simp [exp3]
  have h1 : exp3 1 1 0 = Finsupp.single 1 1 + Finsupp.single 0 1 := by simp [exp3,add_comm]
  have h2 : exp3 1 0 1 = Finsupp.single 2 1 + Finsupp.single 0 1 := by simp [exp3,add_comm]
  simp only [h0,h1,h2,mul_comm (X 0) L,coeff_mul_X]
  have hs₁ : Finsupp.single (1 : Fin 3) 1 ≠ (0 : Fin 3 →₀ ℕ) := by
    intro he; have h := congrArg (fun e : Fin 3 →₀ ℕ => e 1) he; simp at h
  have hs₂ : Finsupp.single (2 : Fin 3) 1 ≠ (0 : Fin 3 →₀ ℕ) := by
    intro he; have h := congrArg (fun e : Fin 3 →₀ ℕ => e 2) he; simp at h
  simp only [L, coeff_add, coeff_C, coeff_C_mul, coeff_single_X, eq_true, and_true,
    and_false, if_true, if_false, hs₁.symm, hs₂.symm, eq_self, mul_zero, zero_add, add_zero, mul_one,
    show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide]
  simp only [coeff_X',hs₁,hs₂,if_false,mul_zero,add_zero]
  exact ⟨trivial,by ring,by ring⟩

/-- Nonconstant rows of the complete coefficient class. -/
def coefficients (k : ℕ) (F : Poly) : CoefficientSpace k :=
  fun α => coeff (monomialExponent α) F

private theorem exp_sum (a b c : ℕ) :
    (exp3 a b c).sum (fun _ n => n) = a+b+c := by
  rw [Finsupp.sum_fintype _ _ (by intro i; rfl), Fin.sum_univ_three]
  simp [exp3]

private theorem exponential_as_index {k : ℕ} (e : Fin 3 →₀ ℕ)
    (he : e ≠ 0) (hd : e.sum (fun _ n => n) ≤ k) :
    ∃ α : MonomialIndex k, monomialExponent α = e := by
  let f : Fin 3 → Fin (k+1) := fun i => ⟨e i, Nat.lt_succ_of_le ((exponent_le_sum e i).trans hd)⟩
  have hf : totalDegree f = e.sum (fun _ n => n) := by
    rw [Finsupp.sum_fintype _ _ (by intro i; rfl)]
    rfl
  let α : MonomialIndex k := ⟨f, by rw [hf]; exact ⟨nonzero_exponent_sum_pos e he,hd⟩⟩
  exact ⟨α,by ext i; simp [α,f,monomialExponent]⟩

private theorem horigin_eval (x : ℝ) : graphLift (fun _ : Plane => x) 0 = ![x,0,0] := by
  funext i
  fin_cases i <;> rfl

private theorem deg_quadraticGraph (q₀ u v r s t : ℝ) :
    (quadraticGraph q₀ u v r s t).totalDegree ≤ 2 := by
  unfold quadraticGraph
  iterate 5 first | apply (totalDegree_add _ _).trans; apply max_le
  all_goals first
  | simp
  | apply (totalDegree_monomial_le _ _).trans
    change (exp3 _ _ _).sum (fun _ n => n) ≤ 2
    rw [exp_sum] <;> decide

private theorem deg_shiftedSquareModel (a b q₀ u v r s t : ℝ) :
    (shiftedSquareModel a b q₀ u v r s t).totalDegree ≤ 4 := by
  unfold shiftedSquareModel
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  exact (totalDegree_pow _ _).trans (by
    have hq : (X 0 - quadraticGraph (q₀-b/(3*a)) u v r s t).totalDegree ≤ 2 :=
      (totalDegree_sub _ _).trans (max_le (by simp) (deg_quadraticGraph _ _ _ _ _ _))
    omega)

private theorem deg_cubicNormalModel (a b c q₀ u v r s t l m : ℝ) :
    (cubicNormalModel a b c q₀ u v r s t l m).totalDegree ≤ 6 := by
  unfold cubicNormalModel
  dsimp only
  have hq : (X 0 - quadraticGraph q₀ u v r s t).totalDegree ≤ 2 :=
    (totalDegree_sub _ _).trans (max_le (by simp) (deg_quadraticGraph _ _ _ _ _ _))
  have hp (k : ℕ) (a : ℝ) :
      (C a * (X 0 - quadraticGraph q₀ u v r s t)^k).totalDegree ≤ k*2 := by
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left k hq)
  iterate 4 first | apply (totalDegree_add _ _).trans; apply max_le
  · exact hp 3 a
  · exact (hp 2 b).trans (by decide)
  · exact (totalDegree_mul _ _).trans (by simpa using hq.trans (by decide : 2 ≤ 6))
  · exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_mul _ _).trans (by simp)

private theorem abs_row_le {F : Poly} {k : ℕ} {e : Fin 3 →₀ ℕ}
    (he : e ≠ 0) (hd : e.sum (fun _ n => n) ≤ k) :
    |coeff e F| ≤ coefficientEuclideanNorm (coefficients k F) := by
  obtain ⟨α,rfl⟩ := exponential_as_index e he hd
  exact abs_le_sqrt_sum_sq (coefficients k F) α

private theorem pderiv_coeff_window {F : Poly} {k : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) (hD : F.totalDegree ≤ k)
    (h : ∀ e : Fin 3 →₀ ℕ, e ≠ 0 → |coeff e F| ≤ ε)
    (i : Fin 3) (e : Fin 3 →₀ ℕ) :
    |coeff e (pderiv i F)| ≤ (k : ℝ)*ε := by
  rw [coeff_polynomialPartial]
  by_cases hz : coeff (e+Finsupp.single i 1) F = 0
  · simpa only [hz,mul_zero,abs_zero] using mul_nonneg (Nat.cast_nonneg k) hε
  have he : e+Finsupp.single i 1 ≠ (0 : Fin 3 →₀ ℕ) := by
    intro he
    have hi := congrArg (fun x : Fin 3 →₀ ℕ => x i) he
    simp [Finsupp.add_apply] at hi
  have hdegree := (le_totalDegree (mem_support_iff.mpr hz)).trans hD
  have hpow : e i+1 ≤ k := by
    have hp := exponent_le_sum (e+Finsupp.single i 1) i
    simpa only [Finsupp.add_apply,Finsupp.single_eq_same] using hp.trans hdegree
  have hcast : ((e i + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hpow
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul hcast (h _ he) (abs_nonneg _) (Nat.cast_nonneg _)

private theorem pderiv_coeff_bound {F : Poly} {k : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) (hD : F.totalDegree ≤ k)
    (h : ∀ e : Fin 3 →₀ ℕ, |coeff e F| ≤ ε) (i : Fin 3) (e : Fin 3 →₀ ℕ) :
    |coeff e (pderiv i F)| ≤ (k : ℝ)*ε :=
  pderiv_coeff_window hε hD (fun e _ => h e) i e

private theorem directional_coeff_bound {F : Poly} {k : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) (hD : F.totalDegree ≤ k)
    (h : ∀ e : Fin 3 →₀ ℕ, |coeff e F| ≤ ε)
    (u : PhysicalSpace) (e : Fin 3 →₀ ℕ) :
    |coeff e (directionalPolynomialPartial u F)| ≤ 3*(k : ℝ)*ε*physicalEuclideanNorm u := by
  have hu (i : Fin 3) : |u i| ≤ physicalEuclideanNorm u := abs_le_sqrt_sum_sq u i
  simp only [directionalPolynomialPartial,coeff_sum,coeff_smul,smul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin 3, physicalEuclideanNorm u * ((k : ℝ)*ε) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (hu i) (pderiv_coeff_bound hε hD h i e)
        (abs_nonneg _) (physicalEuclideanNorm_nonneg _)
    _ = _ := by simp; ring

theorem coefficient_sub_bound (F G : Poly) {k : ℕ} {ε : ℝ}
    (hF : F.totalDegree ≤ k) (hG : G.totalDegree ≤ k) (hε : 0 ≤ ε)
    (h : coefficientEuclideanNorm (coefficients k F - coefficients k G) ≤ ε) :
    ∀ e : Fin 3 →₀ ℕ, e ≠ 0 → |coeff e (F-G)| ≤ ε := by
  intro e he
  by_cases hd : e.sum (fun _ n => n) ≤ k
  · rw [coeff_sub]
    obtain ⟨α,rfl⟩ := exponential_as_index e he hd
    exact (abs_le_sqrt_sum_sq (coefficients k F - coefficients k G) α).trans h
  · have hz : coeff e (F-G) = 0 := by
      apply coeff_eq_zero_of_totalDegree_lt
      have hD := (totalDegree_sub F G).trans (max_le hF hG)
      exact hD.trans_lt (Nat.lt_of_not_ge hd)
    simpa [hz] using hε

private theorem eval_window {F : Poly} {k : ℕ} {ε D : ℝ}
    (hD : 1 ≤ D) (hε : 0 ≤ ε)
    (hF : F.totalDegree ≤ k)
    (h : ∀ e, |coeff e F| ≤ ε)
    (x : PhysicalSpace) (hx : ∀ i, |x i| ≤ D) :
    |eval x F| ≤ ((k+1 : ℕ) : ℝ)^3 * D^k * ε := by
  classical
  let E := F.support
  have hd (e : Fin 3 →₀ ℕ) (he : e ∈ E) : e.sum (fun _ n => n) ≤ k :=
    (le_totalDegree he).trans hF
  let b (e : E) (i : Fin 3) : Fin (k+1) :=
    ⟨e.val i, Nat.lt_succ_of_le ((exponent_le_sum e.val i).trans (hd e.val e.property))⟩
  have hb : Function.Injective b := by
    intro m n hmn
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun hmn i)
  have hc : E.card ≤ (k+1)^3 := by
    have hcard := Fintype.card_le_of_injective b hb
    simpa [Fintype.card_fun] using hcard
  have hsum : |eval x F| ≤ ∑ _e ∈ E, ε*D^k := by
    conv_lhs => rw [F.as_sum,eval_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro e he
    rw [eval_monomial,abs_mul,Finsupp.prod_fintype _ _ (by intro i; simp), Finset.abs_prod]
    have hp : ∏ i : Fin 3, |x i ^ e i| ≤ D^k := by
      calc
        _ ≤ ∏ i : Fin 3, D ^ e i := by
          apply Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => ?_)
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _
        _ = D ^ (e.sum (fun _ n => n)) := by
          rw [Finset.prod_pow_eq_pow_sum, Finsupp.sum_fintype _ _ (by intro i; rfl)]
        _ ≤ _ := pow_le_pow_right₀ hD (hd e he)
    exact mul_le_mul (h e) hp (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) hε
  calc
    _ ≤ _ := hsum
    _ = (E.card : ℝ)*(ε*D^k) := by simp
    _ ≤ ((k+1 : ℕ) : ℝ)^3 * (ε*D^k) := by
      gcongr
      exact_mod_cast hc
    _ = _ := by ring

private def zeroC (F : Poly) : Poly := F - C (coeff 0 F)

private theorem pderiv_zeroC (i : Fin 3) (F : Poly) : pderiv i (zeroC F) = pderiv i F := by
  simp [zeroC, pderiv_C]

private theorem coefficient_zeroC (k : ℕ) (F : Poly) :
    coefficients k (zeroC F) = coefficients k F := by
  funext α
  simp [coefficients,zeroC,coeff_C, Ne.symm (monomialExponent_ne_zero α)]

/-- Canonical quintic representative of the actual derivative phase. -/
def derivativePhase (F : Poly) : Poly := zeroC (pderiv 0 F)

theorem actual_equations (F : Poly) :
    pderiv 0 (derivativePhase F) = pderiv 0 (pderiv 0 F) ∧
    pderiv 0 (pderiv 0 (derivativePhase F)) = pderiv 0 (pderiv 0 (pderiv 0 F)) := by
  simp [derivativePhase,pderiv_zeroC]

private theorem derivativePhase_degree {F : Poly} (hF : F.totalDegree ≤ 6) :
    (derivativePhase F).totalDegree ≤ 5 :=
  (totalDegree_sub_C_le _ _).trans ((totalDegree_polynomialPartial_le 0 F).trans (by omega))

private theorem directional_zeroC (F : Poly) (u : PhysicalSpace) :
    directionalPolynomialPartial u (zeroC F) = directionalPolynomialPartial u F := by
  simp only [directionalPolynomialPartial,pderiv_zeroC]

theorem allRows_eval_bound (F : Poly) {D ε : ℝ}
    (hD : 1 ≤ D) (hε : 0 ≤ ε) (hF : F.totalDegree ≤ 6)
    (hc : ∀ e, e ≠ 0 → |coeff e F| ≤ ε) (x : PhysicalSpace) (hx : ∀ i, |x i| ≤ D) :
    let C₀ := 100000 * D^6 * ε
    (∀ i, |eval x (pderiv i F)| ≤ C₀) ∧
    (∀ i j, |eval x (pderiv i (pderiv j F))| ≤ C₀) ∧
    (∀ i j k, |eval x (pderiv i (pderiv j (pderiv k F)))| ≤ C₀) ∧
    (∀ i j k l, |eval x (pderiv i (pderiv j (pderiv k (pderiv l F))))| ≤ C₀) := by
  dsimp only
  have hc₁ (i) := pderiv_coeff_window hε hF hc i
  have hd₁ (i) : (pderiv i F).totalDegree ≤ 5 :=
    (totalDegree_polynomialPartial_le _ _).trans (by omega)
  have hc₂ (i j) := pderiv_coeff_bound (by positivity) (hd₁ j) (hc₁ j) i
  have hd₂ (i j) : (pderiv i (pderiv j F)).totalDegree ≤ 4 :=
    (totalDegree_polynomialPartial_le _ _).trans (by have := hd₁ j; omega)
  have hc₃ (i j k) := pderiv_coeff_bound (by positivity) (hd₂ j k) (hc₂ j k) i
  have hd₃ (i j k) : (pderiv i (pderiv j (pderiv k F))).totalDegree ≤ 3 :=
    (totalDegree_polynomialPartial_le _ _).trans (by have := hd₂ j k; omega)
  have hc₄ (i j k l) := pderiv_coeff_bound (by positivity) (hd₃ j k l) (hc₃ j k l) i
  have hd₄ (i j k l) : (pderiv i (pderiv j (pderiv k (pderiv l F)))).totalDegree ≤ 2 :=
    (totalDegree_polynomialPartial_le _ _).trans (by have := hd₃ j k l; omega)
  have hpow (m : ℕ) (hm : m ≤ 6) : D^m ≤ D^6 := pow_le_pow_right₀ hD hm
  refine ⟨fun i => ?_, fun i j => ?_, fun i j k => ?_, fun i j k l => ?_⟩
  · refine (eval_window hD (by positivity) (hd₁ i) (hc₁ i) x hx).trans ?_
    norm_num
    calc
      _ ≤ 6^3 * D^6 * (6*ε) := by gcongr <;> first | exact hD | exact hpow 5 (by decide) | norm_num
      _ ≤ _ := by nlinarith [mul_nonneg (pow_nonneg (by linarith : 0 ≤ D) 6) hε]
  · refine (eval_window hD (by positivity) (hd₂ i j) (hc₂ i j) x hx).trans ?_
    norm_num
    calc
      _ ≤ 5^3 * D^6 * (5*(6*ε)) := by gcongr <;> first | exact hD | exact hpow 4 (by decide) | norm_num
      _ ≤ _ := by nlinarith [mul_nonneg (pow_nonneg (by linarith : 0 ≤ D) 6) hε]
  · refine (eval_window hD (by positivity) (hd₃ i j k) (hc₃ i j k) x hx).trans ?_
    norm_num
    calc
      _ ≤ 4^3 * D^6 * (4*(5*(6*ε))) := by gcongr <;> first | exact hD | exact hpow 3 (by decide) | norm_num
      _ ≤ _ := by nlinarith [mul_nonneg (pow_nonneg (by linarith : 0 ≤ D) 6) hε]
  · refine (eval_window hD (by positivity) (hd₄ i j k l) (hc₄ i j k l) x hx).trans ?_
    norm_num
    calc
      _ ≤ 3^3 * D^6 * (3*(4*(5*(6*ε)))) := by gcongr <;> first | exact hD | exact hpow 2 (by decide) | norm_num
      _ ≤ _ := by nlinarith [mul_nonneg (pow_nonneg (by linarith : 0 ≤ D) 6) hε]

private theorem abs_sum2_bound {a b c d R U : ℝ} (ha : |a| ≤ R) (hb : |b| ≤ R)
    (hc : |c| ≤ U) (hd : |d| ≤ U) (hR : 0 ≤ R) (_hU : 0 ≤ U) :
    |a*c+b*d| ≤ 2*R*U := by
  calc
    _ ≤ |a*c|+|b*d| := abs_add _ _
    _ ≤ R*U+R*U := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul ha hc (abs_nonneg _) hR)
        (mul_le_mul hb hd (abs_nonneg _) hR)
    _ = _ := by ring

private theorem three_rows_coercive (a u v r s t : ℝ) {M N : ℝ} (hM : 1 ≤ M) (hN : 0 ≤ N)
    (ha : 1/M ≤ |a|) (hdet : 1/M ≤ |r*t-s^2|)
    (hu : |u| ≤ M) (hv : |v| ≤ M) (hr : |r| ≤ M) (hs : |s| ≤ M) (ht : |t| ≤ M)
    (h : PhysicalSpace)
    (h₀ : |6*a*(h 0-u*h 1-v*h 2)| ≤ N)
    (h₁ : |6*a*(r*h 1+s*h 2)| ≤ N)
    (h₂ : |6*a*(s*h 1+t*h 2)| ≤ N) :
    physicalEuclideanNorm h ≤ 21*M^4*N := by
  have hM0 : 0 < M := by linarith
  have hinv : 0 < 1/M := by positivity
  have divide_pivot (x : ℝ) (hx : |6*a*x| ≤ N) : |x| ≤ M*N := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 6)] at hx
    have h := mul_le_mul_of_nonneg_right ha (abs_nonneg x)
    have hh : (1/M)*|x| ≤ N := by nlinarith [mul_nonneg (abs_nonneg a) (abs_nonneg x)]
    rw [mul_comm M N]
    apply (div_le_iff₀ hM0).mp
    simpa [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hh
  have hfirst := divide_pivot _ h₀
  have hyy := divide_pivot _ h₁
  have hzz := divide_pivot _ h₂
  let U := r*h 1+s*h 2
  let V := s*h 1+t*h 2
  have hsolve₁ : (r*t-s^2)*h 1 = t*U+(-s)*V := by dsimp [U,V]; ring
  have hsolve₂ : (r*t-s^2)*h 2 = (-s)*U+r*V := by dsimp [U,V]; ring
  have hneg : |-s| ≤ M := by simpa using hs
  have hht (x : ℝ) (hx : |(r*t-s^2)*x| ≤ 2*M^2*N) : |x| ≤ 2*M^3*N := by
    rw [abs_mul] at hx
    have h : (1/M)*|x| ≤ 2*M^2*N :=
      (mul_le_mul_of_nonneg_right hdet (abs_nonneg x)).trans hx
    have h' : |x| / M ≤ 2*M^2*N := by
      simpa [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using h
    convert (div_le_iff₀ hM0).mp h' using 1
    ring
  have hybound : |h 1| ≤ 2*M^3*N := by
    apply hht
    rw [hsolve₁]
    exact (abs_sum2_bound ht hneg hyy hzz hM0.le (by positivity)).trans_eq (by ring)
  have hzbound : |h 2| ≤ 2*M^3*N := by
    apply hht
    rw [hsolve₂]
    exact (abs_sum2_bound hneg hr hyy hzz hM0.le (by positivity)).trans_eq (by ring)
  have hM4 : M ≤ M^4 := by
    convert pow_le_pow_right₀ hM (by decide : 1 ≤ 4) using 1
    ring
  have hMx : M*N ≤ M^4*N := mul_le_mul_of_nonneg_right hM4 hN
  have hxbound : |h 0| ≤ 7*M^4*N := by
    let e := h 0-u*h 1-v*h 2
    have hsum : h 0 = e+(u*h 1+v*h 2) := by dsimp [e]; ring
    rw [hsum]
    calc
      _ ≤ |e|+|u*h 1+v*h 2| := abs_add _ _
      _ ≤ M*N+2*M*(2*M^3*N) :=
        add_le_add hfirst (abs_sum2_bound hu hv hybound hzbound hM0.le (by positivity))
      _ ≤ _ := by nlinarith [mul_nonneg (pow_nonneg hM0.le 4) hN]
  have hM3 : M^3 ≤ M^4 := pow_le_pow_right₀ hM (by decide)
  have hN0 : 0 ≤ 7*M^4*N := by positivity
  have htwo : 2*M^3*N ≤ 7*M^4*N := by
    have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM3 (by positivity : 0 ≤ (2:ℝ))) hN
    nlinarith [mul_nonneg (pow_nonneg hM0.le 4) hN]
  have hh : ∀ i : Fin 3, |h i| ≤ 7*M^4*N := by
    intro i
    fin_cases i
    · exact hxbound
    · exact hybound.trans htwo
    · exact hzbound.trans htwo
  have hsq : (physicalEuclideanNorm h)^2 ≤ (21*M^4*N)^2 := by
    rw [physicalEuclideanNorm,coordinateL2Norm_sq, Fin.sum_univ_three]
    have k (i : Fin 3) : (h i)^2 ≤ (7*M^4*N)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hh i) 2
    have h0 := k 0
    have h1 := k 1
    have h2 := k 2
    calc
      _ ≤ (7*M^4*N)^2 + (7*M^4*N)^2 + (7*M^4*N)^2 := by linarith only [h0,h1,h2]
      _ ≤ (21*M^4*N)^2 := by
        nlinarith only [sq_nonneg (7*M^4*N)]
  exact (sq_le_sq₀ (physicalEuclideanNorm_nonneg _) (by positivity)).mp hsq

theorem model_translation_lower (a b q₀ u v r s t M : ℝ) (hM : 1 ≤ M)
    (ha : 1/M ≤ |a|) (hdet : 1/M ≤ |r*t-s^2|)
    (hu : |u| ≤ M) (hv : |v| ≤ M) (hr : |r| ≤ M) (hs : |s| ≤ M) (ht : |t| ≤ M)
    (h : PhysicalSpace) :
    physicalEuclideanNorm h ≤ 21*M^4*
      coefficientEuclideanNorm (coefficients 5
        (directionalPolynomialPartial h (shiftedSquareModel a b q₀ u v r s t))) := by
  let J := directionalPolynomialPartial h (shiftedSquareModel a b q₀ u v r s t)
  let N := coefficientEuclideanNorm (coefficients 5 J)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  obtain ⟨h₀,h₁,h₂⟩ := linear_factor_coeff h a b q₀ u v r s t
  apply three_rows_coercive a u v r s t hM hN ha hdet hu hv hr hs ht h
  · rw [← h₀]
    exact abs_row_le (by intro he; have t := congrArg (fun q : Fin 3 →₀ ℕ => q 0) he; simp [exp3] at t)
      (by rw [exp_sum]; decide)
  · rw [← abs_neg (6*a*(r*h 1+s*h 2)), ← h₁]
    exact abs_row_le (by intro he; have t := congrArg (fun q : Fin 3 →₀ ℕ => q 0) he; simp [exp3] at t)
      (by rw [exp_sum]; decide)
  · rw [← abs_neg (6*a*(s*h 1+t*h 2)), ← h₂]
    exact abs_row_le (by intro he; have t := congrArg (fun q : Fin 3 →₀ ℕ => q 0) he; simp [exp3] at t)
      (by rw [exp_sum]; decide)

private theorem differential_persistence (F : Poly) (a b c q₀ u v r s t l m M δ : ℝ)
    (hF : F.totalDegree ≤ 6) (hM : 1 ≤ M) (hδ : 0 ≤ δ)
    (hη : (21*M^4)*(90*δ) ≤ 1/2)
    (hclose : coefficientEuclideanNorm (coefficients 6 F -
      coefficients 6 (cubicNormalModel a b c q₀ u v r s t l m)) ≤ δ)
    (ha : 1/M ≤ |a|) (hdet : 1/M ≤ |r*t-s^2|)
    (hu : |u| ≤ M) (hv : |v| ≤ M) (hr : |r| ≤ M) (hs : |s| ≤ M) (ht : |t| ≤ M)
    (h : PhysicalSpace) :
    physicalEuclideanNorm h ≤ 42*M^4 *
      coefficientEuclideanNorm (coefficients 5 (directionalPolynomialPartial h (derivativePhase F))) := by
  let F₀ := cubicNormalModel a b c q₀ u v r s t l m
  let Q := shiftedSquareModel a b q₀ u v r s t
  let E := F-F₀
  let J := directionalPolynomialPartial h (derivativePhase F)
  let N := coefficientEuclideanNorm (coefficients 5 J)
  have ha₀ : a ≠ 0 := abs_pos.mp ((by positivity : 0 < 1/M).trans_le ha)
  have hF₀ : F₀.totalDegree ≤ 6 := deg_cubicNormalModel _ _ _ _ _ _ _ _ _ _ _
  have hE : E.totalDegree ≤ 6 := (totalDegree_sub _ _).trans (max_le hF hF₀)
  have hPE : (pderiv 0 E).totalDegree ≤ 5 :=
    (totalDegree_polynomialPartial_le _ _).trans (by omega)
  have hrows := coefficient_sub_bound F F₀ hF hF₀ hδ hclose
  have hbound (e : Fin 3 →₀ ℕ) :=
    directional_coeff_bound (by positivity : 0 ≤ 6*δ) hPE
      (pderiv_coeff_window hδ hE hrows 0) h e
  have hdiff : directionalPolynomialPartial h (pderiv 0 E) =
      J - directionalPolynomialPartial h Q := by
    change directionalPolynomialPartial h (pderiv 0 (F-F₀)) = _
    rw [map_sub, ← directionalPolynomialMap_apply, map_sub, directionalPolynomialMap_apply,
      directionalPolynomialMap_apply]
    have hq := model_first_normal_derivative a b c q₀ u v r s t l m ha₀
    change pderiv 0 F₀ = Q + _ at hq
    rw [hq]
    have hplus (P : Poly) (cc : ℝ) :
        directionalPolynomialPartial h (P+C cc) = directionalPolynomialPartial h P := by
      simp [directionalPolynomialPartial,map_add,pderiv_C]
    rw [hplus]
    unfold J derivativePhase
    rw [directional_zeroC]
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have heach {e : Fin 3 →₀ ℕ} (he : e ≠ 0) (hd : e.sum (fun _ n => n) ≤ 5) :
      |coeff e (directionalPolynomialPartial h Q)| ≤ N+90*δ*physicalEuclideanNorm h := by
    have hk := hbound e
    rw [hdiff,coeff_sub] at hk
    have hc := @abs_row_le J 5 e he hd
    have hb := abs_sub_abs_le_abs_sub (coeff e (directionalPolynomialPartial h Q)) (coeff e J)
    rw [abs_sub_comm] at hb
    norm_num at hk
    linarith only [hk,hc,hb]
  obtain ⟨h₀,h₁,h₂⟩ := linear_factor_coeff h a b q₀ u v r s t
  have hX (y z : ℕ) : exp3 1 y z ≠ 0 := by
    intro he
    have ht' := congrArg (fun q : Fin 3 →₀ ℕ => q 0) he
    simp [exp3] at ht'
  have hstop := three_rows_coercive a u v r s t hM (show 0 ≤ N+90*δ*physicalEuclideanNorm h from
    add_nonneg hN (mul_nonneg (by positivity) (physicalEuclideanNorm_nonneg h))) ha hdet hu hv hr hs ht h
    (by rw [← h₀]; exact heach (hX 0 0) (by rw [exp_sum]; decide))
    (by rw [← abs_neg (6*a*(r*h 1+s*h 2)),← h₁]; exact heach (hX 1 0) (by rw [exp_sum]; decide))
    (by rw [← abs_neg (6*a*(s*h 1+t*h 2)),← h₂]; exact heach (hX 0 1) (by rw [exp_sum]; decide))
  have hh := mul_le_mul_of_nonneg_right hη (physicalEuclideanNorm_nonneg h)
  change physicalEuclideanNorm h ≤ 42*M^4*N
  nlinarith only [hstop,hh]

theorem model_second_normal_derivative (a b c q₀ u v r s t l m : ℝ) (ha : a ≠ 0) :
    pderiv 0 (pderiv 0 (cubicNormalModel a b c q₀ u v r s t l m)) =
      C (6*a) * (X 0-quadraticGraph (q₀-b/(3*a)) u v r s t) := by
  rw [model_first_normal_derivative _ _ _ _ _ _ _ _ _ _ _ ha]
  simp only [map_add,pderiv_C,add_zero,square_normal]

theorem model_normal_pivot (a b c q₀ u v r s t l m : ℝ) (ha : a ≠ 0) :
    pderiv 0 (pderiv 0 (pderiv 0 (cubicNormalModel a b c q₀ u v r s t l m))) =
      C (6*a) := by
  rw [model_second_normal_derivative _ _ _ _ _ _ _ _ _ _ _ ha]
  simp [pderiv_C_mul,q_dx]

private theorem eval_quad_center (q₀ u v r s t x : ℝ) :
    eval (![x,0,0] : PhysicalSpace) (quadraticGraph q₀ u v r s t) = q₀ := by
  simp [quadraticGraph,eval_monomial,Finsupp.prod_fintype,Fin.prod_univ_three,exp3]

def centeredNormal (F : Poly) (x : ℝ) : ℝ :=
  eval (![x,0,0] : PhysicalSpace) (pderiv 0 (pderiv 0 F))

def normalPivot (F : Poly) (x : PhysicalSpace) : ℝ :=
  eval x (pderiv 0 (pderiv 0 (pderiv 0 F)))

def rootDefectBound (M : ℝ) : ℝ := 100000*(3*M^2)^6

private theorem signed_root {f : ℝ → ℝ} {m c D : ℝ}
    (hf : Continuous f) (hc : c ≠ 0) (hD : D < |c|)
    (h₀ : |f (m-1) - c*((m-1)-m)| ≤ D)
    (h₁ : |f (m+1) - c*((m+1)-m)| ≤ D) :
    ∃ x ∈ Set.Icc (m-1) (m+1), f x = 0 := by
  have ho : m-1 ≤ m+1 := by linarith
  have hC (p : ℝ) : |p| ≤ D → -D ≤ p ∧ p ≤ D := abs_le.mp
  rcases lt_or_gt_of_ne hc with hn | hp
  · rw [abs_of_neg hn] at hD
    have hf₀ : 0 ≤ f (m-1) := by nlinarith only [(hC _ h₀).1,hD]
    have hf₁ : f (m+1) ≤ 0 := by nlinarith only [(hC _ h₁).2,hD]
    exact intermediate_value_Icc' ho hf.continuousOn ⟨hf₁,hf₀⟩
  · rw [abs_of_pos hp] at hD
    have hf₀ : f (m-1) ≤ 0 := by nlinarith only [(hC _ h₀).2,hD]
    have hf₁ : 0 ≤ f (m+1) := by nlinarith only [(hC _ h₁).1,hD]
    exact intermediate_value_Icc ho hf.continuousOn ⟨hf₀,hf₁⟩

private theorem window_scale {M : ℝ} (hM : 1 ≤ M) :
    M ≤ M^2 ∧ 1 ≤ M^2 ∧ 1 ≤ 3*M^2 := by
  have hp := mul_le_mul_of_nonneg_right hM (show 0 ≤ M by linarith)
  constructor
  · nlinarith
  · constructor <;> nlinarith

private theorem model_shift_bound {a b q₀ M : ℝ} (hM : 1 ≤ M)
    (ha : 1/M ≤ |a|) (hb : |b| ≤ M) (hq₀ : |q₀| ≤ M) :
    |q₀-b/(3*a)| + 1 ≤ 3*M^2 := by
  have hM0 : 0 < M := by linarith
  have haa : 0 < |a| := (by positivity : 0 < 1/M).trans_le ha
  have hb' : |b/(3*a)| ≤ M^2 := by
    rw [abs_div,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
    apply (div_le_iff₀ (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_left ha (sq_nonneg M)
    have h' : M^2*(1/M) = M := by field_simp; ring
    rw [h'] at h
    nlinarith only [h,hb,mul_nonneg (sq_nonneg M) haa.le]
  have h := (abs_sub q₀ (b/(3*a))).trans (add_le_add hq₀ hb')
  have ⟨h₁,h₂,_⟩ := window_scale hM
  linarith only [h,h₁,h₂]

/-- Same selected normal root exists under a uniformly specified finite
coefficient defect. The jet error is valid through order four at that root. -/
theorem actual_root_persistence (F : Poly) (a b c q₀ u v r s t l m M δ : ℝ)
    (hF : F.totalDegree ≤ 6) (hM : 1 ≤ M) (hδ : 0 ≤ δ)
    (hη : rootDefectBound M * δ < 1/M)
    (hclose : coefficientEuclideanNorm (coefficients 6 F -
      coefficients 6 (cubicNormalModel a b c q₀ u v r s t l m)) ≤ δ)
    (ha : 1/M ≤ |a|) (haM : |a| ≤ M) (hbM : |b| ≤ M) (hq₀ : |q₀| ≤ M) :
    let x₀ := q₀-b/(3*a)
    let F₀ := cubicNormalModel a b c q₀ u v r s t l m
    ∃ x : ℝ, |x-x₀| ≤ 1 ∧ |x| ≤ 3*M^2 ∧ centeredNormal F x=0 ∧
      3/M ≤ |normalPivot F ![x,0,0]| ∧ |normalPivot F ![x,0,0]| ≤ 7*M ∧
      (∀ i j, |eval (![x,0,0] : PhysicalSpace) (pderiv i (pderiv j (F-F₀)))| ≤ rootDefectBound M*δ) ∧
      (∀ i j k, |eval (![x,0,0] : PhysicalSpace) (pderiv i (pderiv j (pderiv k (F-F₀))))| ≤ rootDefectBound M*δ) ∧
      (∀ i j k l, |eval (![x,0,0] : PhysicalSpace) (pderiv i (pderiv j (pderiv k
        (pderiv l (F-F₀)))))| ≤ rootDefectBound M*δ) := by
  dsimp only
  let x₀ := q₀-b/(3*a)
  let F₀ := cubicNormalModel a b c q₀ u v r s t l m
  have hM0 : 0 < M := by linarith
  have haa : 0 < |a| := (by positivity : 0 < 1/M).trans_le ha
  have ha₀ : a ≠ 0 := abs_pos.mp haa
  have hh : centeredNormal F₀ = fun x => 6*a*(x-x₀) := by
    funext x
    rw [centeredNormal,model_second_normal_derivative _ _ _ _ _ _ _ _ _ _ _ ha₀]
    simp [eval_quad_center,x₀]
  have hv (x : ℝ) (hx : |x-x₀| ≤ 1) : |x| ≤ 3*M^2 := by
    have hxx := model_shift_bound hM ha hbM hq₀
    have he : x = (x-x₀)+x₀ := by ring
    conv_lhs => rw [he]
    exact (abs_add _ _).trans ((add_le_add_right hx _).trans (by
      change |x₀|+1 ≤ _ at hxx
      linarith only [hxx]))
  have hF₀ : F₀.totalDegree ≤ 6 := deg_cubicNormalModel _ _ _ _ _ _ _ _ _ _ _
  have hE : (F-F₀).totalDegree ≤ 6 := (totalDegree_sub _ _).trans (max_le hF hF₀)
  have hD : 1 ≤ 3*M^2 := (window_scale hM).2.2
  have hrows (x : ℝ) (hx : |x-x₀| ≤ 1) :=
    allRows_eval_bound (F-F₀) hD hδ hE (coefficient_sub_bound F F₀ hF hF₀ hδ hclose)
      ![x,0,0] (fun i => by fin_cases i; exact hv x hx; all_goals simp; linarith)
  have hr (x : ℝ) (hx : |x-x₀| ≤ 1) :
      |centeredNormal F x - 6*a*(x-x₀)| ≤ rootDefectBound M*δ := by
    have h := (hrows x hx).2.1 0 0
    rw [map_sub,map_sub,map_sub] at h
    change |centeredNormal F x - centeredNormal F₀ x| ≤ rootDefectBound M*δ at h
    rwa [hh] at h
  have hcont : Continuous (centeredNormal F) := by
    apply ((contDiff_evalPolynomial _ (1 : WithTop ℕ∞)).continuous.comp _)
    exact continuous_pi (fun i => by fin_cases i; exact continuous_id; all_goals exact continuous_const)
  obtain ⟨x,hx,hroot⟩ := signed_root hcont (mul_ne_zero (by norm_num) ha₀)
    (hη.trans_le ((by
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
      linarith only [ha, haa.le]) : 1/M ≤ |6*a|))
    (hr (x₀-1) (by rw [show x₀-1-x₀ = -1 by ring]; norm_num))
    (hr (x₀+1) (by rw [show x₀+1-x₀ = 1 by ring]; norm_num))
  have hxdel : |x-x₀| ≤ 1 := abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  obtain ⟨_,h2,h3,h4⟩ := hrows x hxdel
  have hμ := h3 0 0 0
  rw [map_sub,map_sub,map_sub,map_sub,model_normal_pivot _ _ _ _ _ _ _ _ _ _ _ ha₀,eval_C] at hμ
  change |normalPivot F ![x,0,0] - 6*a| ≤ rootDefectBound M*δ at hμ
  have hp := abs_sub_abs_le_abs_sub (normalPivot F ![x,0,0]) (6*a)
  have hm := abs_sub_abs_le_abs_sub (6*a) (normalPivot F ![x,0,0])
  rw [abs_sub_comm] at hm
  have hMinv : 1/M ≤ M := by
    apply (div_le_iff₀ hM0).2
    nlinarith [(window_scale hM).2.1]
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 6)] at hp hm
  have lo : 0 < 1/M := by positivity
  have e : 3 / M = 3*(1/M) := by ring
  exact ⟨x,hxdel,hv x hxdel,hroot,by rw [e]; linarith only [hm,hμ,ha,hη,lo],by
    linarith only [hp,hμ,haM,hη,hMinv],h2,h3,h4⟩

private def normalCoordinates (w : Plane × ℝ) : PhysicalSpace := ![w.2,w.1.1,w.1.2]

private theorem normalCoordinates_smooth (n : WithTop ℕ∞) :
    ContDiff ℝ n normalCoordinates := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_snd
  · exact contDiff_fst.comp contDiff_fst
  · exact contDiff_snd.comp contDiff_fst

theorem actual_implicit_graph (N : Poly) (x : ℝ)
    (hx : eval (![x,0,0] : PhysicalSpace) N = 0)
    (hk : eval (![x,0,0] : PhysicalSpace) (pderiv 0 N) ≠ 0) :
    ∃ g : Plane → ℝ, g 0 = x ∧ ContDiffAt ℝ ∞ g 0 ∧
      (∀ᶠ p in 𝓝 (0 : Plane), eval (graphLift g p) N = 0) := by
  let H (w : Plane × ℝ) := eval (normalCoordinates w) N
  let k := eval (![x,0,0] : PhysicalSpace) (pderiv 0 N)
  have hG : ContDiffAt ℝ ∞ H ((0 : Plane),x) :=
    ((contDiff_evalPolynomial N _).comp (normalCoordinates_smooth _)).contDiffAt
  have hline : HasDerivAt (fun t : ℝ => (![t,0,0] : PhysicalSpace)) ![1,0,0] x := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasDerivAt_id _
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
  have hD := (hasFDerivAt_evalPolynomial N ![x,0,0]).comp_hasDerivAt x hline
  have hu : (![1,0,0] : PhysicalSpace) = Pi.single 0 1 := by
    ext i; fin_cases i <;> simp [Pi.single_apply]
  rw [hu,← (hasFDerivAt_evalPolynomial N ![x,0,0]).fderiv,fderiv_evalPolynomial_single] at hD
  have hH : HasDerivAt (fun t => H ((0 : Plane),t)) k x := hD
  let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 k hk)
  have hL : HasFDerivAt (fun t : ℝ => H ((0 : Plane),t)) (L : ℝ →L[ℝ] ℝ) x := by
    have hl : (L : ℝ →L[ℝ] ℝ) = (1 : ℝ →L[ℝ] ℝ).smulRight k := by
      apply ContinuousLinearMap.ext
      intro t
      rfl
    rw [hl]
    exact hH.hasFDerivAt
  obtain ⟨g,hg,hgd,hgz,_⟩ := original_parameter_local_zero H 0 x ∞ (by simp)
    hG hx L hL
  exact ⟨g,hg,hgd,hgz⟩

def firstRow (N : Poly) (x : PhysicalSpace) (i : Fin 3) : ℝ := eval x (pderiv i N)
def secondRow (N : Poly) (x : PhysicalSpace) (i j : Fin 3) : ℝ :=
  eval x (pderiv i (pderiv j N))

private def graphLinear (g : Plane → ℝ) (p : Plane) : Plane →L[ℝ] PhysicalSpace :=
  ContinuousLinearMap.pi
    ![fderiv ℝ g p,ContinuousLinearMap.fst ℝ ℝ ℝ,ContinuousLinearMap.snd ℝ ℝ ℝ]

private theorem graphLinear_apply (g : Plane → ℝ) (p w : Plane) :
    graphLinear g p w = ![fderiv ℝ g p w,w.1,w.2] := by
  ext i; fin_cases i <;> rfl

private theorem graph_hasFDerivAt (g : Plane → ℝ) (p : Plane)
    (hg : DifferentiableAt ℝ g p) : HasFDerivAt (graphLift g) (graphLinear g p) p := by
  apply hasFDerivAt_pi'.mpr
  intro i
  fin_cases i
  · exact hg.hasFDerivAt
  · exact hasFDerivAt_fst
  · exact hasFDerivAt_snd

private theorem root_first_identity (N : Poly) (g : Plane → ℝ) (p w : Plane)
    (hg : DifferentiableAt ℝ g p) (hroot : ∀ᶠ q in 𝓝 p, eval (graphLift g q) N = 0) :
    ∑ i, firstRow N (graphLift g p) i * (graphLinear g p w) i = 0 := by
  have h := (hasFDerivAt_evalPolynomial N (graphLift g p)).comp p (graph_hasFDerivAt g p hg)
  have hzero : HasFDerivAt (fun q => eval (graphLift g q) N) (0 : Plane →L[ℝ] ℝ) p :=
    (hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq hroot
  have he := congrArg (fun L : Plane →L[ℝ] ℝ => L w) (h.unique hzero)
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.zero_apply,
    polynomialDifferential_apply,firstRow] using he

private theorem graphLinear_component_fderiv (g : Plane → ℝ) (p v w : Plane)
    (hg : ContDiffAt ℝ 2 g p) (i : Fin 3) :
    fderiv ℝ (fun q => graphLinear g q v i) p w =
      (![fderiv ℝ (fderiv ℝ g) p w v,0,0] : PhysicalSpace) i := by
  have hd := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  fin_cases i
  · change fderiv ℝ (fun q => fderiv ℝ g q v) p w = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  · change fderiv ℝ (fun _ : Plane => v.1) p w = _
    simp
  · change fderiv ℝ (fun _ : Plane => v.2) p w = _
    simp

private theorem graphLinear_component_diff (g : Plane → ℝ) (p v : Plane)
    (hg : ContDiffAt ℝ 2 g p) (i : Fin 3) :
    DifferentiableAt ℝ (fun q => graphLinear g q v i) p := by
  have hd := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  fin_cases i
  · change DifferentiableAt ℝ (fun q => fderiv ℝ g q v) p
    exact hd.clm_apply (differentiableAt_const _)
  · exact differentiableAt_const _
  · exact differentiableAt_const _

/-- Exact second differentiation of the actual root equation. -/
theorem root_second_identity (N : Poly) (g : Plane → ℝ) (p v w : Plane)
    (hg : ContDiffAt ℝ 2 g p) (hroot : ∀ᶠ q in 𝓝 p, eval (graphLift g q) N = 0) :
    let A := graphLift g p
    let B := fun i j => secondRow N A i j
    firstRow N A 0 * fderiv ℝ (fderiv ℝ g) p w v +
      ∑ j, (∑ i, B i j * (graphLinear g p w) i) * (graphLinear g p v) j = 0 := by
  dsimp only
  let A := graphLift g p
  let D := graphLinear g p
  let f (i : Fin 3) (q : Plane) := firstRow N (graphLift g q) i
  have hi (i : Fin 3) : HasFDerivAt (f i)
      ((polynomialDifferential (pderiv i N) A).comp D) p := by
    change HasFDerivAt ((fun z : PhysicalSpace => eval z (pderiv i N)) ∘ graphLift g)
      ((polynomialDifferential (pderiv i N) (graphLift g p)).comp (graphLinear g p)) p
    exact (hasFDerivAt_evalPolynomial (pderiv i N) (graphLift g p)).comp p
      (graph_hasFDerivAt g p (hg.differentiableAt (by norm_num)))
  have hfi (i : Fin 3) := (hi i).mul (graphLinear_component_diff g p v hg i).hasFDerivAt
  have he : (fun q => ∑ j, f j q * graphLinear g q v j) =ᶠ[𝓝 p] (fun _ => 0) := by
    have hr : (fun q => eval (graphLift g q) N) =ᶠ[𝓝 p] (fun _ => 0) := hroot
    filter_upwards [hg.eventually (by norm_num),hr.eventuallyEq_nhds] with q hq hrootq
    exact root_first_identity N g q v (hq.differentiableAt (by norm_num)) hrootq
  have hs := HasFDerivAt.sum (u := Finset.univ) (fun i _ => hfi i)
  have hz := (hs.congr_of_eventuallyEq he.symm).fderiv
  have hh := congrArg (fun L : Plane →L[ℝ] ℝ => L w) hz
  simp only [fderiv_const,ContinuousLinearMap.zero_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    ContinuousLinearMap.comp_apply,polynomialDifferential_apply,
    graphLinear_component_fderiv g p v w hg] at hh
  simp only [Pi.zero_apply,mul_comm (D v _)] at hh
  change 0 = ∑ j : Fin 3, (f j p * (![fderiv ℝ (fderiv ℝ g) p w v,0,0] : PhysicalSpace) j +
    D v j * (∑ i : Fin 3, secondRow N A i j * D w i)) at hh
  -- The graph second variation is in the normal slot.
  rw [Finset.sum_add_distrib] at hh
  have hn : (∑ j : Fin 3, f j p * (![fderiv ℝ (fderiv ℝ g) p w v,0,0] : PhysicalSpace) j) =
      firstRow N A 0 * fderiv ℝ (fderiv ℝ g) p w v := by
    simp [Fin.sum_univ_three,f,A]
  rw [hn] at hh
  rw [hh]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

def tangentAxis (i : Fin 2) : Plane := if i=0 then (1,0) else (0,1)

def graphHessian (g : Plane → ℝ) (p : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => fderiv ℝ (fderiv ℝ g) p (tangentAxis i) (tangentAxis j)

def modelHessian (r s t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![r,s;s,t]

private theorem modelHessian_entries {r s t M : ℝ}
    (hr : |r| ≤ M) (hs : |s| ≤ M) (ht : |t| ≤ M) (i j : Fin 2) :
    |modelHessian r s t i j| ≤ M := by
  fin_cases i <;> fin_cases j <;> first | exact hr | exact hs | exact ht

private theorem modelHessian_det (r s t : ℝ) :
    (modelHessian r s t).det = r*t-s^2 := by
  simp [modelHessian,Matrix.det_fin_two_of,pow_two]

theorem model_slope_rows (a b c q₀ u v r s t l m : ℝ) (ha : a ≠ 0) (x : ℝ) :
    let N₀ := pderiv 0 (pderiv 0 (cubicNormalModel a b c q₀ u v r s t l m))
    firstRow N₀ ![x,0,0] 1 = -(6*a*u) ∧ firstRow N₀ ![x,0,0] 2 = -(6*a*v) := by
  dsimp only
  rw [model_second_normal_derivative _ _ _ _ _ _ _ _ _ _ _ ha]
  simp [firstRow,pderiv_C_mul,q_dy,q_dz,pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
    pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2)]

theorem model_second_rows (a b c q₀ u v r s t l m : ℝ) (ha : a ≠ 0) (x : ℝ) :
    secondRow (pderiv 0 (pderiv 0 (cubicNormalModel a b c q₀ u v r s t l m))) ![x,0,0] =
      (!![0,0,0; 0,-(6*a*r),-(6*a*s); 0,-(6*a*s),-(6*a*t)] : Matrix (Fin 3) (Fin 3) ℝ) := by
  let G := pderiv 0 (pderiv 0 (cubicNormalModel a b c q₀ u v r s t l m))
  let Q := quadraticGraph (q₀-b/(3*a)) u v r s t
  have hmod : G = C (6*a)*(X 0-Q) :=
    model_second_normal_derivative _ _ _ _ _ _ _ _ _ _ _ ha
  have hg₀ : pderiv 0 G = C (6*a) :=
    model_normal_pivot _ _ _ _ _ _ _ _ _ _ _ ha
  have h1 : pderiv 1 Q = C u + C r * X 1 + C s * X 2 := q_dy _ _ _ _ _ _
  have h2 : pderiv 2 Q = C v + C s * X 1 + C t * X 2 := q_dz _ _ _ _ _ _
  have hg₁ : pderiv 1 G = -(C (6*a)*(C u + C r * X 1 + C s * X 2)) := by
    rw [hmod]
    simp only [pderiv_C_mul,map_sub,pderiv_X_of_ne (show (0 : Fin 3) ≠ 1 by decide),h1,
      zero_sub,mul_neg]
  have hg₂ : pderiv 2 G = -(C (6*a)*(C v + C s * X 1 + C t * X 2)) := by
    rw [hmod]
    simp only [pderiv_C_mul,map_sub,pderiv_X_of_ne (show (0 : Fin 3) ≠ 2 by decide),h2,
      zero_sub,mul_neg]
  have hn (i : Fin 3) : secondRow G ![x,0,0] i 0 = 0 := by simp [secondRow,hg₀,pderiv_C]
  have hy (i : Fin 3) : secondRow G ![x,0,0] 0 i = 0 := by
    simp only [secondRow]
    rw [polynomialPartial_commute]
    exact hn i
  change secondRow G ![x,0,0] = _
  funext i j
  fin_cases i <;> fin_cases j
  · exact hn 0
  · exact hy 1
  · exact hy 2
  · exact hn 1
  · simp [secondRow,hg₁,pderiv_C_mul,
      pderiv_X_of_ne (show (2 : Fin 3) ≠ 1 by decide)]
  · simp [secondRow,hg₂,pderiv_C_mul,
      pderiv_X_of_ne (show (2 : Fin 3) ≠ 1 by decide)]
  · exact hn 2
  · change eval (![x,0,0] : PhysicalSpace) (pderiv 2 (pderiv 1 G)) = -(6*a*s)
    rw [polynomialPartial_commute]
    simp [hg₂,pderiv_C_mul,pderiv_X_of_ne (show (2 : Fin 3) ≠ 1 by decide)]
  · simp [secondRow,hg₂,pderiv_C_mul,
      pderiv_X_of_ne (show (1 : Fin 3) ≠ 2 by decide)]

private theorem scalar_slope_le {μ a u M : ℝ}
    (hM : 1 ≤ M) (hμ : 3/M ≤ |μ|) (ha : |a| ≤ M) (hu : |u| ≤ M)
    (x n : ℝ) (hxn : μ*x+n=0) (hE : |n-(-(6*a*u))| ≤ 1/M) :
    |x| ≤ 3*M^3 := by
  have hM0 : 0 < M := by linarith
  have hinv : 1/M ≤ M^2 := by
    have hp := (window_scale hM).2.1
    have hh : 1 / M ≤ 1 := by
      apply (div_le_iff₀ hM0).2
      simpa using hM
    exact hh.trans hp
  have h₀ : |6*a*u| ≤ 6*M^2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
    calc
      6 * |a| * |u| ≤ 6*M*M := mul_le_mul
        (mul_le_mul_of_nonneg_left ha (by norm_num)) hu (abs_nonneg _) (by positivity)
      _ = 6*M^2 := by ring
  have hn : |n| ≤ 7*M^2 := by
    have hh := abs_sub_abs_le_abs_sub n (-(6*a*u))
    rw [abs_neg] at hh
    linarith only [hh,hE,h₀,hinv]
  have heq : μ*x = -n := by linarith only [hxn]
  have hp : (3/M) * |x| ≤ 7*M^2 := by
    calc
      _ ≤ |μ| * |x| := mul_le_mul_of_nonneg_right hμ (abs_nonneg _)
      _ = |n| := by rw [← abs_mul,heq,abs_neg]
      _ ≤ _ := hn
  have hmul := mul_le_mul_of_nonneg_right hp hM0.le
  have hm : (3/M)*M = 3 := by field_simp
  have hp' : 3 * |x| ≤ 7*M^3 := calc
    _ = ((3/M) * |x|) * M := by rw [show (3/M) * |x| * M = ((3/M)*M) * |x| by ring,hm]
    _ ≤ _ := hmul.trans_eq (by ring)
  linarith only [hp',pow_nonneg hM0.le 3]

private theorem graphLinear_axis_apply (g : Plane → ℝ) (p : Plane) (j : Fin 2) :
    graphLinear g p (tangentAxis j) =
      ![fderiv ℝ g p (tangentAxis j), (tangentAxis j).1, (tangentAxis j).2] :=
  graphLinear_apply g p _

private theorem graphLinear_axis_entry_le (g : Plane → ℝ) (p : Plane) {M : ℝ}
    (hM : 1 ≤ M) (h : ∀ j : Fin 2, |fderiv ℝ g p (tangentAxis j)| ≤ 3*M^3)
    (i : Fin 3) (j : Fin 2) :
    |(graphLinear g p (tangentAxis j)) i| ≤ 3*M^3 := by
  rw [graphLinear_axis_apply]
  fin_cases i
  · exact h j
  · have k : 1 ≤ 3*M^3 := by nlinarith [one_le_pow₀ hM (n := 3)]
    fin_cases j <;> norm_num [tangentAxis] <;> linarith
  · have k : 1 ≤ 3*M^3 := by nlinarith [one_le_pow₀ hM (n := 3)]
    fin_cases j <;> norm_num [tangentAxis] <;> linarith

private theorem mul_abs_bound {u v R S : ℝ} (hu : |u| ≤ R) (hv : |v| ≤ S) (hR : 0 ≤ R) :
    |u*v| ≤ R*S := by rw [abs_mul]; exact mul_le_mul hu hv (abs_nonneg _) hR

private theorem determinant_perturbation_bound {r s t M e : ℝ} {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : 1 ≤ M) (he : 0 ≤ e) (heM : e ≤ M)
    (hr : |r| ≤ M) (hs : |s| ≤ M) (ht : |t| ≤ M)
    (h : ∀ i j, |A i j - modelHessian r s t i j| ≤ e) :
    |A.det-(r*t-s^2)| ≤ 6*M*e := by
  have hA (i j : Fin 2) : |A i j| ≤ 2*M := by
    have hc := modelHessian_entries hr hs ht i j
    have hh := abs_sub_abs_le_abs_sub (A i j) (modelHessian r s t i j)
    linarith only [hc,hh,h i j,heM]
  have hp (i j k l : Fin 2) :
      |A i j*A k l-modelHessian r s t i j*modelHessian r s t k l| ≤ 3*M*e := by
    let u := modelHessian r s t i j
    let v := modelHessian r s t k l
    have hv : |v| ≤ M := modelHessian_entries hr hs ht k l
    have hsplit : A i j*A k l-u*v=(A i j-u)*v+A i j*(A k l-v) := by ring
    change |A i j*A k l-u*v| ≤ _
    rw [hsplit]
    calc
      _ ≤ |(A i j-u)*v|+|A i j*(A k l-v)| := abs_add _ _
      _ ≤ e*M+(2*M)*e := add_le_add
        (mul_abs_bound (h i j) hv he) (mul_abs_bound (hA i j) (h k l) (by linarith))
      _ = _ := by ring
  rw [Matrix.det_fin_two,← modelHessian_det,Matrix.det_fin_two]
  rw [show A 0 0 * A 1 1 - A 0 1 * A 1 0 -
      (modelHessian r s t 0 0 * modelHessian r s t 1 1 -
        modelHessian r s t 0 1 * modelHessian r s t 1 0) =
      (A 0 0 * A 1 1 - modelHessian r s t 0 0 * modelHessian r s t 1 1) -
      (A 0 1 * A 1 0 - modelHessian r s t 0 1 * modelHessian r s t 1 0) by ring]
  exact (abs_sub _ _).trans ((add_le_add (hp 0 0 1 1) (hp 0 1 1 0)).trans_eq (by ring))

private def tangentSecondRows (B : Fin 3 → Fin 3 → ℝ) (u v : PhysicalSpace) : ℝ :=
  ∑ j, (∑ i, B i j * u i) * v j

private theorem model_tangent_second_rows (a b c q₀ u v r s t l m : ℝ)
    (ha : a ≠ 0) (x : ℝ) (g : Plane → ℝ) (i j : Fin 2) :
    let N₀ := pderiv 0 (pderiv 0 (cubicNormalModel a b c q₀ u v r s t l m))
    tangentSecondRows (secondRow N₀ ![x,0,0]) (graphLinear g 0 (tangentAxis i))
      (graphLinear g 0 (tangentAxis j)) = -(6*a*modelHessian r s t i j) := by
  dsimp only
  rw [model_second_rows a b c q₀ u v r s t l m ha x]
  fin_cases i <;> fin_cases j
  all_goals
    simp [tangentSecondRows,Fin.sum_univ_three,graphLinear_apply,tangentAxis,modelHessian]

private theorem tangentSecondRows_sub (B C : Fin 3 → Fin 3 → ℝ) (u v : PhysicalSpace) :
    tangentSecondRows B u v - tangentSecondRows C u v =
      tangentSecondRows (fun i j => B i j-C i j) u v := by
  simp [tangentSecondRows,sub_mul,Finset.sum_sub_distrib]

private theorem tangentSecondRows_bound (B : Fin 3 → Fin 3 → ℝ) (u v : PhysicalSpace) {K U : ℝ}
    (hK : 0 ≤ K) (hU : 0 ≤ U) (hB : ∀ i j, |B i j| ≤ K)
    (hu : ∀ i, |u i| ≤ U) (hv : ∀ i, |v i| ≤ U) :
    |tangentSecondRows B u v| ≤ 9*K*U^2 := by
  unfold tangentSecondRows
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have ht (j : Fin 3) : |∑ i : Fin 3, B i j * u i| ≤ 3*K*U := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i : Fin 3, K*U := Finset.sum_le_sum (fun i _ => mul_abs_bound (hB i j) (hu i) hK)
      _ = _ := by simp; ring
  calc
    _ ≤ ∑ _j : Fin 3, (3*K*U)*U := Finset.sum_le_sum (fun j _ =>
      mul_abs_bound (ht j) (hv j) (by positivity))
    _ = _ := by simp; ring

private theorem abs_signed_difference {x y ε : ℝ} (h : |x-y| ≤ ε) : |y-x| ≤ ε := by
  simpa only [abs_sub_comm] using h

private theorem hess_quotient_estimate {μ a M e H H₀ X : ℝ}
    (hM : 1 ≤ M) (he : 0 ≤ e) (hμ : 3/M ≤ |μ|) (hμe : |μ-6*a| ≤ e)
    (hH₀ : |H₀| ≤ M) (hclose : |X - (-(6*a*H₀))| ≤ 81*e*M^6)
    (heq : μ*H+X=0) :
    |H-H₀| ≤ 28*e*M^7 := by
  have hM0 : 0 < M := by linarith
  have h1 : M ≤ M^6 := by
    simpa only [pow_one] using pow_le_pow_right₀ hM (by decide : 1 ≤ 6)
  have hΔ : |μ*(H-H₀)| ≤ 82*e*M^6 := by
    have hx : μ*(H-H₀) = -((X-(-(6*a*H₀)))+(μ-6*a)*H₀) := by linear_combination heq
    rw [hx,abs_neg]
    calc
      _ ≤ |X - (-(6*a*H₀))|+|(μ-6*a)*H₀| := abs_add _ _
      _ ≤ 81*e*M^6 + e*M := add_le_add hclose (mul_abs_bound hμe hH₀ he)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left h1 he
        linarith only [h]
  have hΔ' : (3/M)*|H-H₀| ≤ 82*e*M^6 := by
    exact (mul_le_mul_of_nonneg_right hμ (abs_nonneg _)).trans (by simpa only [abs_mul] using hΔ)
  have hm : (3/M)*M = 3 := by field_simp
  have hp := mul_le_mul_of_nonneg_right hΔ' hM0.le
  rw [show (3/M)*|H-H₀| * M = ((3/M)*M) * |H-H₀| by ring,hm,
    show 82*e*M^6*M = 82*(e*M^7) by ring] at hp
  nlinarith only [hp,mul_nonneg he (pow_nonneg hM0.le 7)]

private theorem actual_hessian_conditioning
    (N N₀ : Poly) (g : Plane → ℝ) (x a b c q₀ u v r s t l m M e : ℝ)
    (hN₀ : N₀ = pderiv 0 (pderiv 0 (cubicNormalModel a b c q₀ u v r s t l m)))
    (hM : 1 ≤ M) (ha : 1/M ≤ |a|) (haM : |a| ≤ M)
    (hu : |u| ≤ M) (hv : |v| ≤ M) (hr : |r| ≤ M) (hs : |s| ≤ M) (ht : |t| ≤ M)
    (hdet : 1/M ≤ |r*t-s^2|)
    (he : 0 ≤ e) (heM : e ≤ 1/M)
    (hsmall : 6*M*(28*e*M^7) ≤ 1/(2*M))
    (hg0 : g 0 = x) (hg : ContDiffAt ℝ 2 g 0)
    (hroot : ∀ᶠ q in 𝓝 (0 : Plane), eval (graphLift g q) N = 0)
    (hμ : 3/M ≤ |firstRow N ![x,0,0] 0|)
    (h3 : ∀ i, |firstRow N ![x,0,0] i - firstRow N₀ ![x,0,0] i| ≤ e)
    (h4 : ∀ i j, |secondRow N ![x,0,0] i j - secondRow N₀ ![x,0,0] i j| ≤ e) :
    let μ := firstRow N ![x,0,0] 0
    (∀ i : Fin 2, |fderiv ℝ g 0 (tangentAxis i)| ≤ 3*M^3) ∧
    (∀ i j : Fin 2, |graphHessian g 0 i j-modelHessian r s t i j| ≤ 28*e*M^7) ∧
    (∀ i j : Fin 2, |graphHessian g 0 i j| ≤ 2*M) ∧
    (∀ i j : Fin 2, tangentSecondRows (secondRow N ![x,0,0])
      (graphLinear g 0 (tangentAxis i)) (graphLinear g 0 (tangentAxis j)) =
      -(μ * graphHessian g 0 i j)) ∧
    1/(2*M) ≤ |(graphHessian g 0).det| := by
  dsimp only
  have hM0 : 0 < M := by linarith
  have ha₀ : a ≠ 0 := abs_pos.mp ((by positivity : 0 < 1/M).trans_le ha)
  let A : PhysicalSpace := ![x,0,0]
  let μ := firstRow N A 0
  have hA : graphLift g 0 = A := by simp [graphLift,hg0,A]
  have hNmodel : firstRow N₀ A 0 = 6*a := by
    rw [hN₀,firstRow,model_normal_pivot _ _ _ _ _ _ _ _ _ _ _ ha₀,eval_C]
  have hμe : |μ-6*a| ≤ e := (hNmodel ▸ h3 0)
  have hsl (i : Fin 2) : |fderiv ℝ g 0 (tangentAxis i)| ≤ 3*M^3 := by
    have hD := root_first_identity N g 0 (tangentAxis i) (hg.differentiableAt (by norm_num)) hroot
    rw [hA,Fin.sum_univ_three,graphLinear_axis_apply] at hD
    obtain ⟨hy,hz⟩ := model_slope_rows a b c q₀ u v r s t l m ha₀ x
    fin_cases i
    · apply scalar_slope_le hM hμ haM hu _ (firstRow N A 1)
      · simpa [tangentAxis] using hD
      · have he := h3 1
        rw [hN₀,hy] at he
        exact he.trans heM
    · apply scalar_slope_le hM hμ haM hv _ (firstRow N A 2)
      · simpa [tangentAxis,show (1:Fin 2) ≠ 0 by decide] using hD
      · have he := h3 2
        rw [hN₀,hz] at he
        exact he.trans heM
  have htan (i j : Fin 2) :
      μ*graphHessian g 0 i j + tangentSecondRows (secondRow N A)
        (graphLinear g 0 (tangentAxis i)) (graphLinear g 0 (tangentAxis j)) = 0 := by
    have h := root_second_identity N g 0 (tangentAxis j) (tangentAxis i) hg hroot
    have he : graphLift g 0 = A := hA
    dsimp only at h
    rw [he] at h
    exact h
  have hclose (i j : Fin 2) : |graphHessian g 0 i j-modelHessian r s t i j| ≤ 28*e*M^7 := by
    have ht' := model_tangent_second_rows a b c q₀ u v r s t l m ha₀ x g i j
    have hp := tangentSecondRows_bound (fun k l => secondRow N A k l - secondRow N₀ A k l)
      (graphLinear g 0 (tangentAxis i)) (graphLinear g 0 (tangentAxis j)) he
      (show 0 ≤ 3*M^3 from by positivity) h4
      (fun k => graphLinear_axis_entry_le g 0 hM hsl k i)
      (fun k => graphLinear_axis_entry_le g 0 hM hsl k j)
    rw [← tangentSecondRows_sub,hN₀,ht'] at hp
    have hh : 9*e*(3*M^3)^2 = 81*e*M^6 := by ring
    rw [hh] at hp
    exact hess_quotient_estimate hM he hμ hμe (modelHessian_entries hr hs ht i j) hp (htan i j)
  have hmulInv : 1/(2*M) ≤ M := by
    apply (div_le_iff₀ (by positivity : 0 < 2*M)).2
    nlinarith [(window_scale hM).2.1]
  have hsmall' : 28*e*M^7 ≤ M := by
    have h := mul_le_mul_of_nonneg_right hM (show 0 ≤ 28*e*M^7 by positivity)
    nlinarith only [hsmall,hmulInv,h]
  have hδ := determinant_perturbation_bound hM (show 0 ≤ 28*e*M^7 by positivity) hsmall' hr hs ht hclose
  have hΔ : |r*t-s^2| - |(graphHessian g 0).det| ≤
      |(graphHessian g 0).det - (r*t-s^2)| :=
    (abs_sub_abs_le_abs_sub (r*t-s^2) (graphHessian g 0).det).trans_eq (abs_sub_comm _ _)
  have hhalf : 1/(2*M)+1/(2*M) = 1/M := by ring
  refine ⟨hsl,hclose,fun i j => ?_,fun i j => by linarith only [htan i j],?_⟩
  · have hh := abs_sub_abs_le_abs_sub (graphHessian g 0 i j) (modelHessian r s t i j)
    have hm := modelHessian_entries hr hs ht i j
    linarith only [hh,hm,hclose i j,hsmall']
  · linarith only [hδ,hΔ,hsmall,hdet,hhalf]

private theorem normal_rows_sub (F G : Poly) (x : PhysicalSpace) (i : Fin 3) :
    eval x (pderiv i (pderiv 0 (pderiv 0 (F-G)))) =
      firstRow (pderiv 0 (pderiv 0 F)) x i -
      firstRow (pderiv 0 (pderiv 0 G)) x i := by
  simp [firstRow,map_sub]

private theorem second_normal_rows_sub (F G : Poly) (x : PhysicalSpace) (i j : Fin 3) :
    eval x (pderiv i (pderiv j (pderiv 0 (pderiv 0 (F-G))))) =
      secondRow (pderiv 0 (pderiv 0 F)) x i j -
      secondRow (pderiv 0 (pderiv 0 G)) x i j := by
  simp [secondRow,map_sub]

private theorem matrix_inv_entry_bound (H : Matrix (Fin 2) (Fin 2) ℝ) {M D : ℝ}
    (_hM : 0 ≤ M) (hD : 0 < D)
    (hH : ∀ i j, |H i j| ≤ M) (hd : 1/D ≤ |H.det|) :
    ∀ i j, |H⁻¹ i j| ≤ D*M := by
  have hdet : 0 < |H.det| := (by positivity : 0 < 1/D).trans_le hd
  have hInv : |H.det|⁻¹ ≤ D := by
    exact (inv_le_comm₀ hdet hD).mpr (by simpa [one_div] using hd)
  intro i j
  rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_inv]
  have hA : |H.adjugate i j| ≤ M := by
    rw [Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j
    · exact hH 1 1
    · change |-(H 0 1)| ≤ M
      simpa only [abs_neg] using hH 0 1
    · change |-(H 1 0)| ≤ M
      simpa only [abs_neg] using hH 1 0
    · exact hH 0 0
  exact mul_le_mul hInv hA (abs_nonneg _) hD.le

private theorem derivative_coeff_dist (F : Poly) (a b c q₀ u v r s t l m δ : ℝ)
    (hF : F.totalDegree ≤ 6) (ha : a ≠ 0) (hδ : 0 ≤ δ)
    (hclose : coefficientEuclideanNorm (coefficients 6 F -
      coefficients 6 (cubicNormalModel a b c q₀ u v r s t l m)) ≤ δ) :
    coefficientEuclideanNorm (coefficients 5 (derivativePhase F) -
      coefficients 5 (shiftedSquareModel a b q₀ u v r s t)) ≤
      Real.sqrt (Fintype.card (MonomialIndex 5) : ℝ)*(6*δ) := by
  let F₀ := cubicNormalModel a b c q₀ u v r s t l m
  let Q := shiftedSquareModel a b q₀ u v r s t
  have hF₀ : F₀.totalDegree ≤ 6 := deg_cubicNormalModel _ _ _ _ _ _ _ _ _ _ _
  have hE : (F-F₀).totalDegree ≤ 6 := (totalDegree_sub _ _).trans (max_le hF hF₀)
  have hrows := coefficient_sub_bound F F₀ hF hF₀ hδ hclose
  have hp := pderiv_coeff_window hδ hE hrows 0
  apply coefficientEuclideanNorm_le_of_component_bound _ _ (by positivity)
  intro α
  rw [derivativePhase,coefficient_zeroC]
  have hmodel := model_first_normal_derivative a b c q₀ u v r s t l m ha
  change pderiv 0 F₀ = Q + _ at hmodel
  have h := hp (monomialExponent α)
  rw [map_sub,coeff_sub,hmodel,coeff_add,coeff_C,
    if_neg (Ne.symm (monomialExponent_ne_zero α)),add_zero] at h
  exact h

/-- Numerically explicit conditioning: an input size M records the fixed upper
bounds and inverse pivots. A defect smaller than M^(-22) times an absolute
constant works before any of the phase or model coefficients are chosen. -/
def permittedDefect (M : ℝ) : ℝ := 1 / (10^12 * M^22)

private theorem permittedDefect_small {M δ : ℝ} (hM : 2 ≤ M)
    (hδ : 0 ≤ δ) (hδM : δ ≤ permittedDefect M) :
    rootDefectBound M*δ < 1/M ∧
    6*M*(28*(rootDefectBound M*δ)*M^7) ≤ 1/(2*M) ∧
    21*M^4*(90*δ) ≤ 1/2 := by
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := hM.trans' (by norm_num)
  have h₁ : δ * (10^12*M^22) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp hδM
  have h₂ : rootDefectBound M*δ ≤ (1/2048:ℝ)/(M^10) := by
    rw [le_div_iff₀ (by positivity)]
    unfold rootDefectBound
    have hcon : 100000*(3*M^2)^6 * δ * M^10 = 72900000 * (δ*M^22) := by ring
    rw [hcon]
    nlinarith only [h₁]
  have hpower (n : ℕ) (hn : n ≤ 10) : M^n ≤ M^10 := pow_le_pow_right₀ hM1 hn
  have h₃ (n : ℕ) (hn : n ≤ 10) : rootDefectBound M*δ*M^n ≤ 1/2048 := by
    calc
      _ ≤ rootDefectBound M*δ*M^10 := by
        apply mul_le_mul_of_nonneg_left (hpower n hn)
        unfold rootDefectBound
        positivity
      _ ≤ 1/2048 := (le_div_iff₀ (by positivity)).mp h₂
  have h₄ : δ*M^4 ≤ 1/10000 := by
    have hle : M^4 ≤ M^22 := pow_le_pow_right₀ hM1 (by decide)
    have hh := mul_le_mul_of_nonneg_left hle hδ
    nlinarith only [hh,h₁]
  refine ⟨?_,?_,?_⟩
  · apply (lt_div_iff₀ hM0).2
    have hh := h₃ 1 (by decide)
    simp only [pow_one] at hh
    linarith only [hh]
  · apply (le_div_iff₀ (by positivity : 0 < 2*M)).2
    have hh := h₃ 9 (by decide)
    calc
      _ = 336*(rootDefectBound M*δ*M^9) := by ring
      _ ≤ _ := by linarith only [hh]
  · nlinarith only [h₄]

/-- The full statement of II3584–3589, including the actual local graph
and quantitative pivots for the critical equation of the derivative phase. -/
theorem derivative_phase_reduction
    (M : ℝ) (hM : 2 ≤ M) (a b c q₀ u v r s t l m : ℝ)
    (ha : 1/M ≤ |a|) (hdet : 1/M ≤ |r*t-s^2|)
    (haM : |a| ≤ M) (hb : |b| ≤ M) (_hc : |c| ≤ M) (hq₀ : |q₀| ≤ M)
    (hu : |u| ≤ M) (hv : |v| ≤ M) (hr : |r| ≤ M) (hs : |s| ≤ M) (ht : |t| ≤ M)
    (_hl : |l| ≤ M) (_hm : |m| ≤ M)
    (F : Poly) (hF : F.totalDegree ≤ 6) (δ : ℝ)
    (hδ : 0 ≤ δ) (hδM : δ ≤ permittedDefect M)
    (hclose : coefficientEuclideanNorm (coefficients 6 F -
      coefficients 6 (cubicNormalModel a b c q₀ u v r s t l m)) ≤ δ) :
    let G := derivativePhase F
    let S := shiftedSquareModel a b q₀ u v r s t
    let N := pderiv 0 G
    let x₀ := q₀-b/(3*a)
    G.totalDegree ≤ 5 ∧ coeff 0 G = 0 ∧
    S.totalDegree ≤ 4 ∧
    coefficientEuclideanNorm (coefficients 5 G-coefficients 5 S) ≤
      Real.sqrt (Fintype.card (MonomialIndex 5) : ℝ)*(6*δ) ∧
    N = pderiv 0 (pderiv 0 F) ∧
    pderiv 0 N = pderiv 0 (pderiv 0 (pderiv 0 F)) ∧
    |x₀|+1 ≤ 3*M^2 ∧ 3/M ≤ |3*a| ∧ |3*a| ≤ 3*M ∧
    (∀ i j : Fin 2, |(modelHessian r s t)⁻¹ i j| ≤ M^2) ∧
    (∀ h : PhysicalSpace,
      (1/(42*M^4))*physicalEuclideanNorm h ≤
        coefficientEuclideanNorm (coefficients 5 (directionalPolynomialPartial h G))) ∧
    ∃ g : Plane → ℝ, ContDiffAt ℝ ∞ g 0 ∧ (∀ᶠ p in 𝓝 (0 : Plane), eval (graphLift g p) N = 0) ∧
      |g 0-x₀| ≤ 1 ∧ |g 0| ≤ 3*M^2 ∧
      3/M ≤ |eval (graphLift g 0) (pderiv 0 N)| ∧
      |eval (graphLift g 0) (pderiv 0 N)| ≤ 7*M ∧
      (∀ i, |fderiv ℝ g 0 (tangentAxis i)| ≤ 3*M^3) ∧
      1/(2*M) ≤ |(graphHessian g 0).det| ∧
      (∀ i j : Fin 2, |(graphHessian g 0)⁻¹ i j| ≤ 4*M^2) := by
  dsimp only
  let G := derivativePhase F
  let N := pderiv 0 (pderiv 0 F)
  let F₀ := cubicNormalModel a b c q₀ u v r s t l m
  let N₀ := pderiv 0 (pderiv 0 F₀)
  let x₀ := q₀-b/(3*a)
  let e := rootDefectBound M*δ
  have hM1 : 1 ≤ M := hM.trans' (by norm_num)
  have hM0 : 0 < M := by linarith
  have he : 0 ≤ e := by unfold e rootDefectBound; positivity
  have ha₀ : a ≠ 0 := abs_pos.mp ((by positivity : 0 < 1/M).trans_le ha)
  obtain ⟨he₁,he₂,he₃⟩ := permittedDefect_small hM hδ hδM
  obtain ⟨hN,hN'⟩ := actual_equations F
  have hcoeff := derivative_coeff_dist F a b c q₀ u v r s t l m δ hF ha₀ hδ hclose
  have hstop (h : PhysicalSpace) :
      (1/(42*M^4))*physicalEuclideanNorm h ≤
        coefficientEuclideanNorm (coefficients 5 (directionalPolynomialPartial h G)) := by
    have hh := differential_persistence F a b c q₀ u v r s t l m M δ hF hM1 hδ he₃
      hclose ha hdet hu hv hr hs ht h
    let Nₕ := coefficientEuclideanNorm (coefficients 5 (directionalPolynomialPartial h G))
    have hh' : physicalEuclideanNorm h / (42*M^4) ≤ Nₕ :=
      (div_le_iff₀ (by positivity : 0 < 42*M^4)).2
        (by rw [mul_comm Nₕ (42*M^4)]; exact hh)
    change (1/(42*M^4))*physicalEuclideanNorm h ≤ Nₕ
    convert hh' using 1 <;> ring
  have hminv (i j : Fin 2) : |(modelHessian r s t)⁻¹ i j| ≤ M^2 := by
    have hh := matrix_inv_entry_bound _ hM0.le hM0 (modelHessian_entries hr hs ht)
      (by rwa [modelHessian_det]) i j
    simpa [pow_two] using hh
  obtain ⟨x,hx₀,hx,hroot,hμlo,hμhi,_,h3,h4⟩ :=
    actual_root_persistence F a b c q₀ u v r s t l m M δ hF hM1 hδ he₁ hclose ha haM hb hq₀
  have hμ0 : normalPivot F ![x,0,0] ≠ 0 := abs_pos.mp ((by positivity : 0 < 3/M).trans_le hμlo)
  obtain ⟨g,hg0,hg,hgz⟩ := actual_implicit_graph N x hroot hμ0
  have hrow (i : Fin 3) := h3 i 0 0
  have hrow' (i j : Fin 3) := h4 i j 0 0
  have hp (i : Fin 3) : |firstRow N ![x,0,0] i - firstRow N₀ ![x,0,0] i| ≤ e := by
    exact (normal_rows_sub F F₀ ![x,0,0] i) ▸ hrow i
  have hp' (i j : Fin 3) : |secondRow N ![x,0,0] i j - secondRow N₀ ![x,0,0] i j| ≤ e := by
    exact (second_normal_rows_sub F F₀ ![x,0,0] i j) ▸ hrow' i j
  obtain ⟨hslope,_,hentries,_,hD⟩ :=
    actual_hessian_conditioning N N₀ g x a b c q₀ u v r s t l m M e rfl hM1
      ha haM hu hv hr hs ht hdet he he₁.le he₂ hg0 (hg.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)) hgz hμlo hp hp'
  have hAi (i j : Fin 2) :
      |(graphHessian g 0)⁻¹ i j| ≤ 4*M^2 := by
    have hh := matrix_inv_entry_bound (graphHessian g 0) (show 0 ≤ 2*M by positivity)
      (show 0 < 2*M by positivity) hentries hD i j
    exact hh.trans_eq (by ring)
  have hgp : graphLift g 0 = ![x,0,0] := by simp [graphLift,hg0]
  refine ⟨derivativePhase_degree hF, ?_, deg_shiftedSquareModel _ _ _ _ _ _ _ _,hcoeff,
    hN,hN',model_shift_bound hM1 ha hb hq₀,?_,?_,hminv,hstop,g,hg,?_,?_,?_,?_,?_,hslope,hD,hAi⟩
  · simp [derivativePhase,zeroC]
  · rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
    have hh := mul_le_mul_of_nonneg_left ha (show 0 ≤ (3 : ℝ) by norm_num)
    simpa [div_eq_mul_inv,mul_assoc] using hh
  · rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
    exact mul_le_mul_of_nonneg_left haM (by norm_num)
  · simpa only [hN] using hgz
  · simpa only [hg0] using hx₀
  · simpa only [hg0] using hx
  · simpa only [hgp,hN',normalPivot] using hμlo
  · simpa only [hgp,hN',normalPivot] using hμhi

end PaperII.DerivativeReduction
