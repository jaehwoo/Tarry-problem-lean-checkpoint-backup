import QChart
import Haar
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

noncomputable section
namespace PaperII.Chart
open Matrix PaperII.Regular
/-- II359, the three divisors in strict upper-entry order. -/
def divisors (E : Sides) : Mat :=
  Matrix.diagonal ![E.e 0 / E.e 1, E.e 0 / E.e 2, E.e 1 / E.e 2]

theorem divisors_det (E : Sides) : (divisors E).det = ratio E := by
  rw [divisors, Matrix.det_diagonal, Fin.prod_univ_three, ratio_eq]
  simp [mul_assoc]

def normalizedAngular (E : Sides) (x y z : ℝ) : Mat :=
  (divisors E)⁻¹ * angular x y z

theorem normalizedAngular_det (E : Sides) (x y z : ℝ) :
    (normalizedAngular E x y z).det = (ratio E)⁻¹ * (-8 / D x y z ^ 2) := by
  rw [normalizedAngular, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, divisors_det, angular_det]

/-- Translation and angular blocks of the change to normalized tangent variables. -/
def tangent (E : Sides) (x y z : ℝ) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks (rotation x y z * (PaperII.Regular.diag E).val)⁻¹ 0 0 (normalizedAngular E x y z)

theorem tangent_det (E : Sides) (x y z : ℝ) :
    (tangent E x y z).det = density E * (-8 / D x y z ^ 2) := by
  rw [tangent, Matrix.det_fromBlocks_zero₂₁, Matrix.det_nonsing_inv,
    Matrix.det_mul, rotation_det, one_mul, normalizedAngular_det,density]
  rw [Ring.inverse_eq_inv, _root_.mul_inv_rev]
  ring

theorem tangent_abs (E : Sides) (x y z : ℝ) :
    |(tangent E x y z).det| = density E * (8 / D x y z ^ 2) := by
  rw [tangent_det, abs_mul, abs_of_pos (density_pos E), abs_div,
    abs_neg, abs_of_nonneg (sq_nonneg (D x y z))]
  norm_num

theorem tangent_bounds (E : Sides) (x y z : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    density E * (1/2) ≤ |(tangent E x y z).det| ∧
    |(tangent E x y z).det| ≤ density E * 8 := by
  have hd := posD x y z
  obtain ⟨ha,hb⟩ := rangeD x y z hx hy hz
  rw [tangent_abs]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (density_pos E).le
    rw [le_div_iff₀ (sq_pos_of_pos hd)]
    nlinarith
  · apply mul_le_mul_of_nonneg_left _ (density_pos E).le
    rw [div_le_iff₀ (sq_pos_of_pos hd)]
    nlinarith

#print axioms normalizedAngular_det
#print axioms tangent_abs
#print axioms tangent_bounds
