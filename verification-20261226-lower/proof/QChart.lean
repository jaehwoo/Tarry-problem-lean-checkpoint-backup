import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
noncomputable section
namespace PaperII.Chart
open Matrix
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
def D (x y z : ℝ) := 1+x*x+y*y+z*z
theorem posD (x y z : ℝ) : 0 < D x y z := by
  unfold D
  nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg z]
theorem rangeD (x y z : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    1 ≤ D x y z ∧ D x y z ≤ 4 := by
  rw [abs_le] at hx hy hz
  unfold D
  constructor <;> nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg z]

def numerator (x y z : ℝ) : Mat :=
  !![1+x*x-y*y-z*z, 2*(x*y-z), 2*(x*z+y);
     2*(x*y+z), 1-x*x+y*y-z*z, 2*(y*z-x);
     2*(x*z-y), 2*(y*z+x), 1-x*x-y*y+z*z]

def rotation (x y z : ℝ) : Mat := (D x y z)⁻¹ • numerator x y z

theorem numerator_det (x y z : ℝ) : (numerator x y z).det = D x y z ^ 3 := by
  simp [numerator,Matrix.det_fin_three,D]
  ring

theorem rotation_det (x y z : ℝ) : (rotation x y z).det = 1 := by
  rw [rotation, Matrix.det_smul, numerator_det, Fintype.card_fin,
    ← mul_pow, inv_mul_cancel₀ (posD x y z).ne', one_pow]

/-- Columns are derivatives in x,y,z. Rows are the strict upper entries
(12,13,23) in II359, so the angular determinant has negative sign. -/
def angularNum (x y z : ℝ) : Mat := !![-y,x,-1; -z,1,x; -1,-z,y]
def angular (x y z : ℝ) : Mat := (2 / D x y z) • angularNum x y z

theorem angular_num_det (x y z : ℝ) : (angularNum x y z).det = -D x y z := by
  simp [angularNum,Matrix.det_fin_three,D]
  ring
theorem angular_det (x y z : ℝ) : (angular x y z).det = -8 / D x y z ^ 2 := by
  rw [angular, Matrix.det_smul, angular_num_det,Fintype.card_fin]
  have hp := posD x y z
  field_simp
  ring

theorem gram0 (x y z : ℝ) (j : Fin 3) :
    ((numerator x y z)ᵀ * numerator x y z) 0 j =
    (D x y z ^ 2 • (1 : Mat)) 0 j := by
  fin_cases j <;> simp [numerator,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply,D] <;> ring

theorem gram1 (x y z : ℝ) (j : Fin 3) :
    ((numerator x y z)ᵀ * numerator x y z) 1 j =
    (D x y z ^ 2 • (1 : Mat)) 1 j := by
  fin_cases j <;> simp [numerator,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply,D] <;> ring

theorem gram2 (x y z : ℝ) (j : Fin 3) :
    ((numerator x y z)ᵀ * numerator x y z) 2 j =
    (D x y z ^ 2 • (1 : Mat)) 2 j := by
  fin_cases j <;> simp [numerator,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply,D] <;> ring

theorem gram (x y z : ℝ) :
    (numerator x y z)ᵀ * numerator x y z = D x y z ^ 2 • (1 : Mat) := by
  ext i j
  fin_cases i
  · exact gram0 x y z j
  · exact gram1 x y z j
  · exact gram2 x y z j

theorem rotation_orthogonal (x y z : ℝ) :
    (rotation x y z)ᵀ * rotation x y z = 1 := by
  rw [rotation,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,gram,
    smul_smul,smul_smul]
  have h : (D x y z)⁻¹ * (D x y z)⁻¹ * D x y z ^ 2 = 1 := by
    rw [← sq, ← mul_pow,inv_mul_cancel₀ (posD x y z).ne',one_pow]
  rw [h,one_smul]

#print axioms rotation_det
#print axioms rotation_orthogonal
#print axioms angular_det
