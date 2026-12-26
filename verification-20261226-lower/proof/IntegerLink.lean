import D4Core
import RowCertificate
namespace PaperI.PortfolioSlopes
open PaperI.IntegerRows

def atZeroInt (p : ℤ) : ℚ := (p : ℚ) / 1296

theorem scaled_int_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (q : ℚ) :
    (q⁻¹ • A.map (fun z : ℤ => (z : ℚ))).det = (A.det : ℚ) / q ^ n := by
  rw [Matrix.det_smul, ← Int.cast_det, Fintype.card_fin, inv_pow,
    mul_comm, ← div_eq_mul_inv]

theorem link_integer (m : Model) (A : List Vec) (f : ℤ) (r c : Equiv.Perm (Fin 34))
    (entries : ∀ i j, treeMatrix m (r i) (c j) = atZeroInt (mat A i j))
    (det : (mat A : Matrix (Fin 34) (Fin 34) ℤ).det = f)
    (result : |(f : ℚ) / 1296 ^ 34| = expectedQ m) :
    |(minorMatrix m (modelStates m)).det| = expected m := by
  apply actual_abs_det_of_rational m (expectedQ m)
  rw [← Matrix.abs_det_submatrix_equiv_equiv r c (rationalMatrix m)]
  have h : (rationalMatrix m).submatrix r c = ((1296 : ℚ)⁻¹) •
      (mat A : Matrix (Fin 34) (Fin 34) ℤ).map (fun z : ℤ => (z : ℚ)) := by
    rw [← treeMatrix_eq]
    funext i j
    rw [Matrix.submatrix_apply, entries]
    change atZeroInt (mat A i j) = (1296 : ℚ)⁻¹ * (mat A i j : ℤ)
    rw [atZeroInt, div_eq_mul_inv, mul_comm]
  rw [h, scaled_int_det, det]
  exact result
#print axioms link_integer
end PaperI.PortfolioSlopes
