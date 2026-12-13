import PaperILean.OriginalNullModelBoxGeometry
import Mathlib.Algebra.MvPolynomial.Funext

/-! Complexification of the original full phase. The normal polynomial remains
the derivative of the original coefficient class, including its constant term
after differentiation. -/

noncomputable section
namespace PaperI
open scoped BigOperators

abbrev OriginalComplexNullParameters := ℂ × ℂ

def originalComplexNormal {k : ℕ} (F : CoefficientSpace k) (n : ℕ) (x : Fin 3 → ℂ) : ℂ :=
  (originalNormalPolynomial F n).eval₂ Complex.ofRealHom x

theorem originalComplexNormal_real {k : ℕ} (F : CoefficientSpace k) (n : ℕ) (x : PhysicalSpace) :
    originalComplexNormal F n (fun i => (x i : ℂ)) = (originalNormalPhase F n x : ℂ) := by
  rw [originalNormalPhase_eq_eval]
  exact (MvPolynomial.eval₂_comp Complex.ofRealHom x (originalNormalPolynomial F n)).symm

theorem originalNormalPolynomial_sub' {k : ℕ} (F G : CoefficientSpace k) (n : ℕ) :
    originalNormalPolynomial (F-G) n = originalNormalPolynomial F n-originalNormalPolynomial G n := by
  simpa only [originalNormalPolynomial, originalNormalLinear_apply] using
    (show originalNormalLinear n (coefficientPolynomial (F-G)) =
      originalNormalLinear n (coefficientPolynomial F)-originalNormalLinear n (coefficientPolynomial G) by
      rw [show coefficientPolynomial (F-G) = coefficientPolynomial F - coefficientPolynomial G from
        congrArg Subtype.val ((coefficientPolynomialEquiv k).map_sub F G), map_sub])

theorem originalComplexNormal_sub {k : ℕ} (F G : CoefficientSpace k) (n : ℕ) (x : Fin 3 → ℂ) :
    originalComplexNormal (F-G) n x = originalComplexNormal F n x-originalComplexNormal G n x := by
  unfold originalComplexNormal
  rw [originalNormalPolynomial_sub', MvPolynomial.eval₂_sub]

private theorem original_iterated_normal_monomial (a : Fin 3 →₀ ℕ) (c : ℝ) (n : ℕ) :
    originalNormalLinear n (MvPolynomial.monomial a c) =
      MvPolynomial.monomial (a - Finsupp.single 0 n) (c * ((a 0).descFactorial n : ℝ)) := by
  induction n with
  | zero => simp [originalNormalLinear]
  | succ n ih =>
    rw [show originalNormalLinear (n+1) (MvPolynomial.monomial a c) =
        MvPolynomial.pderiv 0 (originalNormalLinear n (MvPolynomial.monomial a c)) from rfl,
      ih, MvPolynomial.pderiv_monomial, tsub_tsub, ← Finsupp.single_add,
      Nat.descFactorial_succ, Nat.cast_mul, Finsupp.tsub_apply, Finsupp.single_eq_same]
    congr 1
    ring

theorem originalComplexNormal_sum {k : ℕ} (F : CoefficientSpace k) (n : ℕ) (x : Fin 3 → ℂ) :
    originalComplexNormal F n x = ∑ a : MonomialIndex k,
      (F a : ℂ) * (((monomialExponent a 0).descFactorial n : ℕ) : ℂ) *
        ∏ i : Fin 3, x i ^ ((monomialExponent a - Finsupp.single 0 n : Fin 3 →₀ ℕ) i) := by
  unfold originalComplexNormal originalNormalPolynomial
  rw [← originalNormalLinear_apply, coefficientPolynomial_eq_sum, map_sum, MvPolynomial.eval₂_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [original_iterated_normal_monomial, MvPolynomial.eval₂_monomial, Finsupp.prod_fintype]
  · simp
  · intro i
    simp

private theorem original_descFactorial_le_pow_add (a n : ℕ) : a.descFactorial n ≤ (a+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.descFactorial_succ, pow_succ]
    exact (Nat.mul_le_mul (show a-n ≤ a+1 by omega) ih).trans_eq (Nat.mul_comm _ _)

theorem originalComplexNormal_norm_bound {k : ℕ} (F : CoefficientSpace k) (n : ℕ) (R : ℝ)
    (hR : 1 ≤ R) (x : Fin 3 → ℂ) (hx : ∀ i, ‖x i‖ ≤ R) :
    ‖originalComplexNormal F n x‖ ≤
      Fintype.card (MonomialIndex k) * ((k : ℝ)+1)^n * R^k * coefficientEuclideanNorm F := by
  rw [originalComplexNormal_sum]
  have hi (a : MonomialIndex k) : ‖(F a : ℂ)‖ ≤ coefficientEuclideanNorm F := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_le_sqrt_sum_sq F a
  have hn (a : MonomialIndex k) : ‖(((monomialExponent a 0).descFactorial n : ℕ) : ℂ)‖ ≤
      ((k : ℝ)+1)^n := by
    rw [Complex.norm_natCast]
    exact_mod_cast (original_descFactorial_le_pow_add (monomialExponent a 0) n).trans
      (Nat.pow_le_pow_left (by have := (a.val 0).isLt; simp; omega) n)
  have hprod (a : MonomialIndex k) : ‖∏ i : Fin 3, x i ^ ((monomialExponent a - Finsupp.single 0 n : Fin 3 →₀ ℕ) i)‖ ≤ R^k := by
    simp only [norm_prod, norm_pow]
    calc
      _ ≤ ∏ i : Fin 3, R ^ ((monomialExponent a - Finsupp.single 0 n : Fin 3 →₀ ℕ) i) := by
        apply Finset.prod_le_prod (fun _ _ => by positivity)
        intro i _
        exact pow_le_pow_left₀ (norm_nonneg _) (hx i) _
      _ = R ^ (∑ i : Fin 3, (monomialExponent a - Finsupp.single 0 n : Fin 3 →₀ ℕ) i) := by
        rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ R^k := by
        apply pow_le_pow_right₀ hR
        have he (i : Fin 3) : (monomialExponent a - Finsupp.single 0 n : Fin 3 →₀ ℕ) i ≤ (a.val i).val := by
          rw [Finsupp.tsub_apply, monomialExponent_apply]
          exact Nat.sub_le _ _
        exact (Finset.sum_le_sum fun i _ => he i).trans a.property.2
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _a : MonomialIndex k, coefficientEuclideanNorm F * ((k : ℝ)+1)^n * R^k := by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (hi a) (hn a) (norm_nonneg _) (coefficientEuclideanNorm_nonneg _))
        (hprod a) (norm_nonneg _)
        (mul_nonneg (coefficientEuclideanNorm_nonneg _) (by positivity))
    _ = _ := by simp; ring

theorem originalComplexNormal_analytic {k : ℕ} (F : CoefficientSpace k) (n : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x : E → Fin 3 → ℂ) {S : Set E}
    (hx : ∀ i, AnalyticOnNhd ℂ (fun p => x p i) S) :
    AnalyticOnNhd ℂ (fun p => originalComplexNormal F n (x p)) S := by
  simp only [originalComplexNormal_sum]
  apply Finset.analyticOnNhd_sum
  intro a _
  apply analyticOnNhd_const.mul
  apply Finset.analyticOnNhd_prod
  intro i _
  exact (hx i).pow _

def originalNullModelFiber {K : Type*} [Field K] (r B γ : K) (p : K × K) (u : K) : Fin 3 → K :=
  ![u + originalNullModelCenter r B γ p.1 p.2, (originalNullModelParameters γ p).1, p.2]

def originalNullModelFiberPolynomial (r B γ : ℝ) : Fin 3 → MvPolynomial (Fin 3) ℝ :=
  let u := MvPolynomial.X (0 : Fin 3)
  let s := MvPolynomial.X (1 : Fin 3)
  let t := MvPolynomial.X (2 : Fin 3)
  ![u + MvPolynomial.C (r/2)*s^2 + MvPolynomial.C B*s*t + MvPolynomial.C (B*γ/6)*t^3,
    s + MvPolynomial.C (γ/2)*t^2,t]

theorem originalNullModelFiberPolynomial_eval (r B γ : ℝ) (x : Fin 3 → ℂ) :
    (fun i => (originalNullModelFiberPolynomial r B γ i).eval₂ Complex.ofRealHom x) =
      originalNullModelFiber (r : ℂ) (B : ℂ) (γ : ℂ) (x 1,x 2) (x 0) := by
  funext i
  fin_cases i <;> simp [originalNullModelFiberPolynomial, originalNullModelFiber,
    originalNullModelParameters, originalNullModelCenter] <;> ring

theorem originalNullModelFiberPolynomial_eval_real (r B γ : ℝ) (x : PhysicalSpace) :
    (fun i => MvPolynomial.eval x (originalNullModelFiberPolynomial r B γ i)) =
      originalNullModelFiber r B γ (x 1,x 2) (x 0) := by
  funext i
  fin_cases i <;> simp [originalNullModelFiberPolynomial, originalNullModelFiber,
    originalNullModelParameters, originalNullModelCenter] <;> ring

theorem originalComplexNormal_exact_model {k : ℕ} (F₀ : CoefficientSpace k)
    (f : ℝ → ℝ) (r B γ lam mu K : ℝ) (hrγ : r*γ = 0)
    (hF₀ : ∀ x, phase F₀ x = f (originalNullModelInvariant r B γ x) +
      lam*originalNullModelTangential γ x + mu*x 2 + K) (n : ℕ) (hn : 1 ≤ n)
    (p : OriginalComplexNullParameters) (u : ℂ) :
    originalComplexNormal F₀ n (originalNullModelFiber (r : ℂ) (B : ℂ) (γ : ℂ) p u) =
      originalComplexNormal F₀ n ![u,0,0] := by
  let normal := originalNormalPolynomial F₀ n
  let fiber := originalNullModelFiberPolynomial r B γ
  let axis : Fin 3 → MvPolynomial (Fin 3) ℝ := ![MvPolynomial.X (0 : Fin 3),0,0]
  have hIdent : MvPolynomial.aeval fiber normal = MvPolynomial.aeval axis normal := by
    apply MvPolynomial.funext
    intro x
    change (MvPolynomial.eval x : MvPolynomial (Fin 3) ℝ →+* ℝ)
      (MvPolynomial.eval₂ MvPolynomial.C fiber normal) =
      (MvPolynomial.eval x : MvPolynomial (Fin 3) ℝ →+* ℝ)
        (MvPolynomial.eval₂ MvPolynomial.C axis normal)
    rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
    have hc : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id ℝ := by ext a; simp
    rw [hc]
    change MvPolynomial.eval (fun i => MvPolynomial.eval x (fiber i)) normal =
      MvPolynomial.eval (fun i => MvPolynomial.eval x (axis i)) normal
    have ha : (fun i => MvPolynomial.eval x (axis i)) = ![x 0,0,0] := by
      funext i
      fin_cases i <;> simp [axis]
    rw [ha, show (fun i => MvPolynomial.eval x (fiber i)) = _ from
      originalNullModelFiberPolynomial_eval_real r B γ x]
    change MvPolynomial.eval _ (originalNormalPolynomial F₀ n) = MvPolynomial.eval _ (originalNormalPolynomial F₀ n)
    rw [← originalNormalPhase_eq_eval, ← originalNormalPhase_eq_eval]
    have he : originalUpperAffineEval (originalNullModelFlow r B γ (x 1) (x 2)) ![x 0,0,0] =
        originalNullModelFiber r B γ (x 1,x 2) (x 0) := by
      funext i
      fin_cases i <;> simp [originalUpperAffineEval, originalNullModelFlow,
        originalNullModelFiber, originalNullModelParameters]
    rw [← he, ← originalUpperCoefficientPullback_normal F₀ _ n hn,
      originalNullModelFlow_coefficients F₀ f r B γ lam mu K hrγ hF₀]
  let eval : MvPolynomial (Fin 3) ℝ →+* ℂ :=
    MvPolynomial.eval₂Hom Complex.ofRealHom ![u,p.1,p.2]
  have he : eval (MvPolynomial.eval₂ MvPolynomial.C fiber normal) =
      eval (MvPolynomial.eval₂ MvPolynomial.C axis normal) := congrArg eval hIdent
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left] at he
  have hc : eval.comp MvPolynomial.C = Complex.ofRealHom := by ext a; simp [eval]
  rw [hc] at he
  change MvPolynomial.eval₂ Complex.ofRealHom (fun i =>
      MvPolynomial.eval₂ Complex.ofRealHom ![u,p.1,p.2] (fiber i)) normal =
    MvPolynomial.eval₂ Complex.ofRealHom (fun i =>
      MvPolynomial.eval₂ Complex.ofRealHom ![u,p.1,p.2] (axis i)) normal at he
  rw [show (fun i => MvPolynomial.eval₂ Complex.ofRealHom ![u,p.1,p.2] (fiber i)) =
      originalNullModelFiber (r : ℂ) (B : ℂ) (γ : ℂ) p u by
      simpa using originalNullModelFiberPolynomial_eval r B γ ![u,p.1,p.2]] at he
  have ha : (fun i => MvPolynomial.eval₂ Complex.ofRealHom ![u,p.1,p.2] (axis i)) = ![u,0,0] := by
    funext i
    fin_cases i <;> simp [axis]
  rw [ha] at he
  exact he

end PaperI
