import PaidFourDyadic
import Mathlib.LinearAlgebra.Matrix.Block

/-! II2350–2361, II2833–2851. In homogeneous degree w, set u = 1,
v = X. The restricted column Q^k u^(4-k-j) v^j is then
(a + b X)^k X^j for Q = a u² + b uv. The pure longitudinal
row is multiplied by w. A positive transverse index r is multiplied
by r. Thus each entry is obtained from an actual polynomial coefficient.
Rows and columns here are both in increasing transverse order. -/
noncomputable section
open Polynomial Finset
namespace PaperII.Quartic

def linear (a b : ℝ) : ℝ[X] := C b * X + C a

def scalarFactor (w r : ℕ) : ℝ := if r = 0 then w else r

def scalarBlock (n w k offset : ℕ) (a b : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => scalarFactor w (offset+i.val) *
    ((linear a b)^k * X^j.val).coeff (offset+i.val)

theorem weighted_block (n w k : ℕ) (a b : ℝ) :
    (scalarBlock n w k 0 a b).det = ∏ i : Fin n, scalarFactor w i.val * a^k := by
  refine (Matrix.det_of_lowerTriangular _ ?_).trans ?_
  · intro i j hij
    change i.val < j.val at hij
    rw [scalarBlock,Matrix.of_apply,zero_add,coeff_mul_X_pow',if_neg (not_le.mpr hij),mul_zero]
  · apply prod_congr rfl
    intro i _
    simp [scalarBlock, coeff_mul_X_pow', coeff_zero_eq_eval_zero, linear]

theorem grid_block (n w k : ℕ) (a b : ℝ) :
    (scalarBlock n w k k a b).det = ∏ i : Fin n, scalarFactor w (k+i.val) * b^k := by
  have hp : (linear a b).natDegree ≤ 1 := by
    unfold linear
    rw [natDegree_add_C]
    simpa using natDegree_C_mul_X_pow_le b 1
  have hc : ((linear a b)^k).coeff k = b^k := by
    have h : ((linear a b)^k).coeff (k*1) = (linear a b).coeff 1 ^ k :=
      coeff_pow_of_natDegree_le hp
    simpa [linear] using h
  have hd : ((linear a b)^k).natDegree ≤ k := by
    simpa using natDegree_pow_le_of_le k hp
  refine (Matrix.det_of_upperTriangular ?_).trans ?_
  · intro i j hij
    change j.val < i.val at hij
    have hl : j.val ≤ k+i.val := by omega
    have hq : k < k+i.val-j.val := by omega
    rw [scalarBlock,Matrix.of_apply,coeff_mul_X_pow',if_pos hl,
      coeff_eq_zero_of_natDegree_lt (hd.trans_lt hq),mul_zero]
  · apply prod_congr rfl
    intro i _
    simp only [scalarBlock, Matrix.of_apply, coeff_mul_X_pow, hc]

#print axioms weighted_block
#print axioms grid_block
end PaperII.Quartic
