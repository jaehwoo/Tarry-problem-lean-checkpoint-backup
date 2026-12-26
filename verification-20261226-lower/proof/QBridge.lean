import QDensity
import QVelocity
import FinalProjection

noncomputable section
namespace PaperII.Chart
open Matrix PaperI PaperII.Regular

theorem normalized_velocity (E : Sides) (x y z a b c : ℝ) :
    divisors E *ᵥ (normalizedAngular E x y z *ᵥ ![a,b,c]) =
      upper ((rotation x y z)ᵀ * velocity x y z a b c) := by
  have h : IsUnit (divisors E).det := by
    rw [divisors_det]
    exact isUnit_iff_ne_zero.mpr (ratio_pos E).ne'
  rw [angular_velocity, normalizedAngular, Matrix.mulVec_mulVec,
    ← mul_assoc, Matrix.mul_nonsing_inv _ h, one_mul]

theorem normalized_translation (E : Sides) (x y z : ℝ) (v : Fin 3 → ℝ) :
    let B := rotation x y z * (PaperII.Regular.diag E).val
    B *ᵥ (B⁻¹ *ᵥ v) = v := by
  have h : IsUnit (rotation x y z * (PaperII.Regular.diag E).val).det := by
    rw [Matrix.det_mul,rotation_det,one_mul]
    exact isUnit_iff_ne_zero.mpr (PaperII.Regular.diag E).property.ne'
  dsimp only
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h, Matrix.one_mulVec]

theorem left_body_velocity (U : Mat) (hu : Uᵀ * U = 1) (x y z a b c : ℝ) :
    (U * rotation x y z)ᵀ * (U * velocity x y z a b c) =
      (2/D x y z) • raw x y z a b c := by
  rw [Matrix.transpose_mul, mul_assoc, ← mul_assoc Uᵀ U, hu, one_mul, body_velocity]

def tangentSix (E : Sides) (x y z : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (tangent E x y z)

theorem multiplied_projection (E : Sides) (x y z : ℝ)
    (F : Jet) (O : rotationGroup3) {σ : ℝ} (hs : 0 < σ)
    (hl : Lower (J E.e (shapeRatios E) F) σ) :
    ∃ rows : Fin 6 ↪ Out, (σ/51)^6 * (density E * (8 / D x y z ^ 2)) ≤
    |(((fixedJacobian E.e (shapeRatios E) F O).submatrix rows id) * tangentSix E x y z).det| := by
  obtain ⟨rows,h⟩ := fixed_six_projection E.e (shapeRatios E) F O hs hl
  refine ⟨rows,?_⟩
  rw [Matrix.det_mul, abs_mul, tangentSix, Matrix.det_reindex_self, tangent_abs]
  have hp := density_pos E
  exact mul_le_mul_of_nonneg_right h (by positivity)

#print axioms normalized_velocity
#print axioms normalized_translation
#print axioms left_body_velocity
#print axioms multiplied_projection

def angularField (E : Sides) (u : Fin 3 → ℝ) : Mat :=
  Matrix.of fun i j => omega (shapeRatios E) (tensor u) (i,j)

def skewOf (v : Fin 3 → ℝ) : Mat := skew (v 0) (v 1) (v 2)

theorem field_eq_skew (E : Sides) (u : Fin 3 → ℝ) :
    angularField E u = skewOf (divisors E *ᵥ u) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp +decide [angularField, omega, shapeRatios,
    pair, divisors, Matrix.mulVec_diagonal, skewOf, skew]

theorem field_body (E : Sides) (x y z a b c : ℝ) :
    angularField E (normalizedAngular E x y z *ᵥ ![a,b,c]) =
      (rotation x y z)ᵀ * velocity x y z a b c := by
  rw [field_eq_skew,normalized_velocity,body_velocity]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [raw,upper,skewOf,skew] <;> ring

/-- II475 in the actual angular field of Shape.lean. -/
theorem angular_derivative (E : Sides) (x y z a b c : ℝ) (i j : Fin 3) :
    HasDerivAt (fun t => rotation (path x a t) (path y b t) (path z c t) i j)
      ((rotation x y z * angularField E (normalizedAngular E x y z *ᵥ ![a,b,c])) i j) 0 := by
  have hrot : rotation x y z * (rotation x y z)ᵀ = 1 :=
    Matrix.mul_eq_one_comm.mp (rotation_orthogonal x y z)
  rw [field_body, ← mul_assoc, hrot,one_mul]
  exact actual_velocity x y z a b c i j

#print axioms angular_derivative
