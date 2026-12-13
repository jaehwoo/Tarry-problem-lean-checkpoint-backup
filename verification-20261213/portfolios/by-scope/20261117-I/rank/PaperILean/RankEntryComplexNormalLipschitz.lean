import PaperILean.OriginalModelBoxComplexPolynomial
import Mathlib.Analysis.Calculus.MeanValue

/-! Fixed-degree spatial variation of the actual complexified normal
polynomial, with every original coefficient included. -/

namespace PaperI.RankEntryComplexNormalLipschitz

open Set Metric

private theorem norm_pow_le_radius {k m : ℕ} (hm : m ≤ k) {R : ℝ}
    (hR : 1 ≤ R) {x : ℂ} (hx : ‖x‖ ≤ R) : ‖x^m‖ ≤ R^k := by
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) hx _).trans (pow_le_pow_right₀ hR hm)

private theorem monomial_factor_difference {k m : ℕ} (hm : m ≤ k) {R : ℝ}
    (hR : 1 ≤ R) {x y : ℂ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖x^m-y^m‖ ≤ (k : ℝ)*R^k*‖x-y‖ := by
  have hnx : x ∈ closedBall (0 : ℂ) R := by simpa [mem_closedBall,dist_zero_right] using hx
  have hny : y ∈ closedBall (0 : ℂ) R := by simpa [mem_closedBall,dist_zero_right] using hy
  refine (convex_closedBall (0 : ℂ) R).norm_image_sub_le_of_norm_deriv_le
    (f := fun t : ℂ => t^m) (C := (k : ℝ)*R^k)
    (fun t _ => ((hasDerivAt_id t).pow m).differentiableAt) ?_ hny hnx
  intro t ht
  have hder : HasDerivAt (fun t : ℂ => t^m) ((m : ℂ)*t^(m-1)) t := by
    simpa using (hasDerivAt_id t).pow m
  rw [hder.deriv, norm_mul, Complex.norm_natCast]
  refine mul_le_mul (by exact_mod_cast hm) ?_ (norm_nonneg _) (Nat.cast_nonneg k)
  exact norm_pow_le_radius ((Nat.sub_le m 1).trans hm) hR
    (by simpa [mem_closedBall,dist_zero_right] using ht)

private theorem monomial_difference {k : ℕ} (e : Fin 3 → ℕ) (hdeg : ∀ i, e i ≤ k)
    {R E : ℝ} (hR : 1 ≤ R) (hE : 0 ≤ E) (x y : Fin 3 → ℂ)
    (hx : ∀ i, ‖x i‖ ≤ R) (hy : ∀ i, ‖y i‖ ≤ R)
    (hxy : ∀ i, ‖x i-y i‖ ≤ E) :
    ‖(∏ i : Fin 3, (x i)^(e i)) - (∏ i : Fin 3, (y i)^(e i))‖ ≤ (3*(k : ℝ))*R^(3*k)*E := by
  let a := fun i : Fin 3 => x i ^ (e i)
  let b := fun i : Fin 3 => y i ^ (e i)
  have ha (i : Fin 3) : ‖a i‖ ≤ R^k := norm_pow_le_radius (hdeg i) hR (hx i)
  have hb (i : Fin 3) : ‖b i‖ ≤ R^k := norm_pow_le_radius (hdeg i) hR (hy i)
  have hd (i : Fin 3) : ‖a i-b i‖ ≤ (k : ℝ)*R^k*E :=
    (monomial_factor_difference (hdeg i) hR (hx i) (hy i)).trans
      (mul_le_mul_of_nonneg_left (hxy i) (by positivity))
  change ‖(∏ i : Fin 3, a i) - (∏ i : Fin 3, b i)‖ ≤ _
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  have heq : a 0*a 1*a 2-b 0*b 1*b 2 =
      (a 0-b 0)*a 1*a 2 + b 0*(a 1-b 1)*a 2 + b 0*b 1*(a 2-b 2) := by ring
  rw [heq]
  calc
    _ ≤ (‖(a 0-b 0)*a 1*a 2‖ + ‖b 0*(a 1-b 1)*a 2‖) + ‖b 0*b 1*(a 2-b 2)‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ ((k : ℝ)*R^k*E*R^k*R^k + R^k*((k : ℝ)*R^k*E)*R^k) +
         R^k*R^k*((k : ℝ)*R^k*E) := by
      simp only [norm_mul]
      have hpow : 0 ≤ R^k := by positivity
      have hde : 0 ≤ (k : ℝ)*R^k*E := by positivity
      have h₁ := mul_le_mul (mul_le_mul (hd 0) (ha 1) (norm_nonneg _) hde) (ha 2)
        (norm_nonneg _) (mul_nonneg hde hpow)
      have h₂ := mul_le_mul (mul_le_mul (hb 0) (hd 1) (norm_nonneg _) hpow) (ha 2)
        (norm_nonneg _) (mul_nonneg hpow hde)
      have h₃ := mul_le_mul (mul_le_mul (hb 0) (hb 1) (norm_nonneg _) hpow) (hd 2)
        (norm_nonneg _) (mul_nonneg hpow hpow)
      exact add_le_add (add_le_add h₁ h₂) h₃
    _ = _ := by rw [show 3*k=k+k+k by omega, pow_add, pow_add]; ring

theorem complex_normal_polynomial_lipschitz {k : ℕ} (F : CoefficientSpace k) (n : ℕ)
    {R E : ℝ} (hR : 1 ≤ R) (hE : 0 ≤ E) (x y : Fin 3 → ℂ)
    (hx : ∀ i, ‖x i‖ ≤ R) (hy : ∀ i, ‖y i‖ ≤ R) (hxy : ∀ i, ‖x i-y i‖ ≤ E) :
    ‖originalComplexNormal F n x - originalComplexNormal F n y‖ ≤
      (Fintype.card (MonomialIndex k) : ℝ) * ((k : ℝ)+1)^n * (3*(k : ℝ))*R^(3*k)*
        coefficientEuclideanNorm F * E := by
  rw [originalComplexNormal_sum, originalComplexNormal_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  let B := ((k : ℝ)+1)^n * (3*(k : ℝ))*R^(3*k)*coefficientEuclideanNorm F * E
  calc
    _ ≤ ∑ _ : MonomialIndex k, B := by
      apply Finset.sum_le_sum
      intro j _
      let e := fun i => (monomialExponent j - Finsupp.single 0 n : Fin 3 →₀ ℕ) i
      let f : ℂ := (F j : ℂ) * (((monomialExponent j 0).descFactorial n : ℕ) : ℂ)
      change ‖f*(∏ i : Fin 3, x i ^ (e i)) - f*(∏ i : Fin 3, y i ^ (e i))‖ ≤ B
      rw [← mul_sub, norm_mul]
      have hf : ‖f‖ ≤ coefficientEuclideanNorm F * ((k : ℝ)+1)^n := by
        dsimp [f]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
        apply mul_le_mul (abs_le_sqrt_sum_sq F j) ?_ (Nat.cast_nonneg _) (coefficientEuclideanNorm_nonneg F)
        have hm0 : monomialExponent j 0 ≤ k+1 := by simp
        exact_mod_cast (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left hm0 _)
      have he (i : Fin 3) : e i ≤ k := by
        have hi := (j.val i).isLt
        unfold e
        rw [Finsupp.tsub_apply, monomialExponent_apply]
        omega
      have hmono := monomial_difference e he hR hE x y hx hy hxy
      calc
        _ ≤ (coefficientEuclideanNorm F * ((k : ℝ)+1)^n) * ((3*(k : ℝ))*R^(3*k)*E) :=
          mul_le_mul hf hmono (norm_nonneg _) (by have := coefficientEuclideanNorm_nonneg F; positivity)
        _ = B := by dsimp [B]; ring
    _ = _ := by simp [B]; ring

end PaperI.RankEntryComplexNormalLipschitz
