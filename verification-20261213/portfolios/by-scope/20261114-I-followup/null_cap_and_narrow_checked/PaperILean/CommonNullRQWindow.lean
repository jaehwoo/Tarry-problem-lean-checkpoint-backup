import PaperILean.CommonNullPartition
import PaperILean.OriginalUpperNormalPullback

/-! Physical center and matrix entries give the coordinate ceiling used
in the common null band count. -/

namespace PaperI.CommonNullAssignment

open Matrix

private theorem original_upper_coordinates_from_physical
    {g : Fin 6 → ℝ} {D : Fin 3 → ℝ} {A R : ℝ}
    (hD : ∀ i, D i ≠ 0) (hInv : ∀ i, |(D i)⁻¹| ≤ R)
    (hM : ∀ i j, |(diagonal D * originalUpperLinearMatrix g) i j| ≤ A)
    (hC : ∀ i, |(diagonal D *ᵥ (![g 2,g 4,g 5] : Fin 3 → ℝ)) i| ≤ A) :
    ∀ j, |g j| ≤ R*A := by
  have entry {x : ℝ} {i : Fin 3} (h : |D i*x|≤A) : |x|≤R*A := by
    have he : x = (D i)⁻¹*(D i*x) := by rw [← mul_assoc,inv_mul_cancel₀ (hD i),one_mul]
    conv_lhs => rw [he,abs_mul]
    exact mul_le_mul (hInv i) h (abs_nonneg _) ((abs_nonneg _).trans (hInv i))
  intro j
  fin_cases j
  · apply entry (i:=0)
    simpa [originalUpperLinearMatrix] using hM 0 1
  · apply entry (i:=0)
    simpa [originalUpperLinearMatrix] using hM 0 2
  · apply entry (i:=0)
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using hC 0
  · apply entry (i:=1)
    simpa [originalUpperLinearMatrix] using hM 1 2
  · apply entry (i:=1)
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using hC 1
  · apply entry (i:=2)
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using hC 2

private theorem normalized_upper_bound {g r : Fin 6 → ℝ} {A B : ℝ}
    (hA : 1≤A) (hB : 1≤B)
    (hg : ∀ j, |g j|≤A) (hr : ∀ j, |r j|≤B) :
    ∀ j, |originalUpperAffineComp g r j|≤4*(A*B) := by
  have h₀ (i : Fin 6) := (hg i).trans (le_mul_of_one_le_right (by linarith : 0≤A) hB)
  have h₁ (i : Fin 6) := (hr i).trans (le_mul_of_one_le_left (by linarith : 0≤B) hA)
  have h₂ (i j : Fin 6) : |g i*r j|≤A*B := by
    rw [abs_mul]
    exact mul_le_mul (hg i) (hr j) (abs_nonneg _) (by linarith)
  have h₃ : 0≤A*B := by positivity
  intro j
  fin_cases j
  · change |g 0+r 0|≤_
    linarith only [abs_add (g 0) (r 0), h₀ 0,h₁ 0,h₃]
  · change |g 1+r 1+g 0*r 3|≤_
    linarith only [abs_add (g 1+r 1) (g 0*r 3),abs_add (g 1) (r 1),h₀ 1,h₁ 1,h₂ 0 3,h₃]
  · change |g 2+r 2+g 0*r 4+g 1*r 5|≤_
    linarith only [abs_add (g 2+r 2+g 0*r 4) (g 1*r 5),abs_add (g 2+r 2) (g 0*r 4),
      abs_add (g 2) (r 2),h₀ 2,h₁ 2,h₂ 0 4,h₂ 1 5]
  · change |g 3+r 3|≤_
    linarith only [abs_add (g 3) (r 3), h₀ 3,h₁ 3,h₃]
  · change |g 4+r 4+g 3*r 5|≤_
    linarith only [abs_add (g 4+r 4) (g 3*r 5),abs_add (g 4) (r 4),h₀ 4,h₁ 4,h₂ 3 5,h₃]
  · change |g 5+r 5|≤_
    linarith only [abs_add (g 5) (r 5),h₀ 5,h₁ 5,h₃]

/-- The physical window gives one ceiling both for the RQ coordinates and
for their conditioned normalization, including the sum of the null plane
coordinates used in the band input. -/
theorem actual_rq_physical_coordinate_window {g r : Fin 6 → ℝ} {D : Fin 3 → ℝ}
    {P d₁ : ℝ} {physPow qPow : ℕ} (hP : 2≤P) (hd₁ : 0<d₁) (hd : d₁≤1)
    (hD : ∀ i, 0<D i) (hInv : ∀ i, (D i)⁻¹ ≤ 2*d₁⁻¹)
    (hM : ∀ i j, |(diagonal D * originalUpperLinearMatrix g) i j| ≤ P^physPow)
    (hC : ∀ i, |(diagonal D *ᵥ (![g 2,g 4,g 5] : Fin 3 → ℝ)) i| ≤ P^physPow)
    (hr : ∀ j, |r j| ≤ P^qPow) :
    let k := physPow+qPow+5
    let T := P^k*d₁⁻¹
    let u := originalUpperAffineComp g r
    2≤T ∧ (∀ j, |g j|≤T ∧ |u j|≤T) ∧ |u 4|+|u 5|+|u 3|≤T ∧
      Real.log T≤(k+1 : ℝ)*(1+Real.log P+Real.log d₁⁻¹) := by
  dsimp only
  let k := physPow+qPow+5
  let T := P^k*d₁⁻¹
  let A := 2*d₁⁻¹*P^physPow
  let B := P^qPow
  let u := originalUpperAffineComp g r
  have hP₁ : 1≤P := by linarith
  have hInv₁ : 1≤d₁⁻¹ := (one_le_inv₀ hd₁).mpr hd
  have hA : 1≤A := by
    dsimp [A]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hP₁)
  have hB : 1≤B := one_le_pow₀ hP₁
  have hG : ∀ j,|g j|≤A :=
    original_upper_coordinates_from_physical (fun i => (hD i).ne')
      (fun i => by rw [abs_of_pos (inv_pos.mpr (hD i))]; exact hInv i) hM hC
  have hU : ∀ j,|u j|≤4*(A*B) := normalized_upper_bound hA hB hG hr
  have h₃ : 12*(A*B)≤T := by
    have hP₅ : (24:ℝ)≤P^5 := (show (24:ℝ)≤2^5 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) hP 5)
    calc
      _ = 24*(P^physPow*P^qPow*d₁⁻¹) := by dsimp [A,B]; ring
      _ ≤ P^5*(P^physPow*P^qPow*d₁⁻¹) := mul_le_mul_of_nonneg_right hP₅ (by positivity)
      _ = T := by dsimp [T,k]; rw [pow_add,pow_add]; ring
  have hAux : A≤4*(A*B) := by
    have h := le_mul_of_one_le_right (show 0≤A by linarith) hB
    have hAB := one_le_mul_of_one_le_of_one_le hA hB
    linarith
  have hAux₂ : 4*(A*B)≤T := by
    have hAB := one_le_mul_of_one_le_of_one_le hA hB
    linarith
  have hT : 2≤T := by
    have hAB := one_le_mul_of_one_le_of_one_le hA hB
    linarith
  change 2≤T ∧ (∀ j, |g j|≤T ∧ |u j|≤T) ∧ |u 4|+|u 5|+|u 3|≤T ∧ _
  exact ⟨hT,fun j => ⟨(hG j).trans (hAux.trans hAux₂),(hU j).trans hAux₂⟩,
    by linarith only [hU 4,hU 5,hU 3,h₃],
    rq_window_log_bound hP hT hInv₁ le_rfl⟩

end PaperI.CommonNullAssignment
