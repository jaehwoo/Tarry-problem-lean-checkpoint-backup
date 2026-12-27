import SXVSampleData
import RowCertificate
namespace PaperII.SVChart
open PaperI.IntegerRows

def atZeroInt (p : ℤ) : ℚ := (p : ℚ) / 46656

theorem scaled_int_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (q : ℚ) :
    (q⁻¹ • A.map (fun z : ℤ => (z : ℚ))).det = (A.det : ℚ) / q ^ n := by
  rw [Matrix.det_smul, ← Int.cast_det, Fintype.card_fin, inv_pow,
    mul_comm, ← div_eq_mul_inv]

theorem link_integer (m : Model) (A : List Vec) (f : ℤ) (r c : Equiv.Perm (Fin 83))
    (entries : ∀ i j, treeMatrix m (r i) (c j) = atZeroInt (mat A i j))
    (det : (mat A : Matrix (Fin 83) (Fin 83) ℤ).det = f)
    (result : |(f : ℚ) / 46656 ^ 83| = expectedQ m) :
    |(minorMatrix m (modelStates m)).det| = expected m := by
  apply actual_abs_det_of_rational m (expectedQ m)
  rw [← Matrix.abs_det_submatrix_equiv_equiv r c (rationalMatrix m)]
  have h : (rationalMatrix m).submatrix r c = ((46656 : ℚ)⁻¹) •
      (mat A : Matrix (Fin 83) (Fin 83) ℤ).map (fun z : ℤ => (z : ℚ)) := by
    rw [← treeMatrix_eq]
    funext i j
    rw [Matrix.submatrix_apply, entries]
    change atZeroInt (mat A i j) = (46656 : ℚ)⁻¹ * (mat A i j : ℤ)
    rw [atZeroInt, div_eq_mul_inv, mul_comm]
  rw [h, scaled_int_det, det]
  exact result
#print axioms scaled_int_det
#print axioms link_integer
end PaperII.SVChart
