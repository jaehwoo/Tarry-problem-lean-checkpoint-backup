import PaperILean.FiniteSlopesProduct
import PaperILean.FiniteSlopesRoot6Data
import PaperILean.FiniteSlopesActual6W1
import PaperILean.FiniteSlopesActual6W2
import PaperILean.FiniteSlopesActual6W3
import PaperILean.FiniteSlopesActual6W4
import PaperILean.FiniteSlopesActual6W5
import PaperILean.FiniteSlopesActual6W6
import PaperILean.FiniteSlopesActual6W7
import PaperILean.FiniteSlopesActual6W8
import PaperILean.FiniteSlopesActual6W9
import PaperILean.FiniteSlopesActual6W10
import PaperILean.FiniteSlopesActual6W11
import PaperILean.FiniteSlopesActual6W12

namespace PaperI.FiniteSlopes.Actual6
open DetCertificate Polynomial

private noncomputable def factors : ℕ → Coeffs
  | 0 => Block6W1.factor
  | 1 => Block6W2.factor
  | 2 => Block6W3.factor
  | 3 => Block6W4.factor
  | 4 => Block6W5.factor
  | 5 => Block6W6.factor
  | 6 => Block6W7.factor
  | 7 => Block6W8.factor
  | 8 => Block6W9.factor
  | 9 => Block6W10.factor
  | 10 => Block6W11.factor
  | 11 => Block6W12.factor
  | _ => []

private noncomputable def orders : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 10
  | 7 => 16
  | 8 => 16
  | 9 => 15
  | 10 => 10
  | 11 => 6
  | _ => 0

private theorem block_factor_1 :
    decode Block6W1.factor = decode (prod [[1]]) :=
  same_sound (show same Block6W1.factor (prod [[1]]) = true from rfl)

private theorem block_factor_2 :
    decode Block6W2.factor = decode (prod [[-1]]) :=
  same_sound (show same Block6W2.factor (prod [[-1]]) = true from rfl)

private theorem block_factor_3 :
    decode Block6W3.factor = decode (prod [[1]]) :=
  same_sound (show same Block6W3.factor (prod [[1]]) = true from rfl)

private theorem block_factor_4 :
    decode Block6W4.factor = decode (prod [[2]]) :=
  same_sound (show same Block6W4.factor (prod [[2]]) = true from rfl)

private theorem block_factor_5 :
    decode Block6W5.factor = decode (prod [[4]]) :=
  same_sound (show same Block6W5.factor (prod [[4]]) = true from rfl)

private theorem block_factor_6 :
    decode Block6W6.factor = decode (prod [[-48]]) :=
  same_sound (show same Block6W6.factor (prod [[-48]]) = true from rfl)

private theorem block_factor_7 :
    decode Block6W7.factor = decode (prod [[-16], [1, 0, 4], [-1, 5, -6, 1]]) :=
  same_sound (show same Block6W7.factor (prod [[-16], [1, 0, 4], [-1, 5, -6, 1]]) = true from rfl)

private theorem block_factor_8 :
    decode Block6W8.factor = decode (prod [[-32], [-1, 2], [1, 6], [1, -1, 2], [1, -5, 6, 6]]) :=
  same_sound (show same Block6W8.factor (prod [[-32], [-1, 2], [1, 6], [1, -1, 2], [1, -5, 6, 6]]) = true from rfl)

private theorem block_factor_9 :
    decode Block6W9.factor = decode (prod [[36], [1, 0, 4], [1, -3, 9, 8, 60, -180, 36]]) :=
  same_sound (show same Block6W9.factor (prod [[36], [1, 0, 4], [1, -3, 9, 8, 60, -180, 36]]) = true from rfl)

private theorem block_factor_10 :
    decode Block6W10.factor = decode (prod [[-8], [1, 6], [1, 6, 2], [1, -2, 40, -60, 60]]) :=
  same_sound (show same Block6W10.factor (prod [[-8], [1, 6], [1, 6, 2], [1, -2, 40, -60, 60]]) = true from rfl)

private theorem block_factor_11 :
    decode Block6W11.factor = decode (prod [[-1], [-1, -15, -160, -200, -300, 100]]) :=
  same_sound (show same Block6W11.factor (prod [[-1], [-1, -15, -160, -200, -300, 100]]) = true from rfl)

private theorem block_factor_12 :
    decode Block6W12.factor = decode (prod [[1], [1, 30, 90, 20]]) :=
  same_sound (show same Block6W12.factor (prod [[1], [1, 30, 90, 20]]) = true from rfl)

private theorem overall_factor :
    decode (prod ((List.range (2*6)).map factors)) = Root6.gInt := by
  rw [Root6.gInt_eq_factor_list]
  change decode (prod [Block6W1.factor, Block6W2.factor, Block6W3.factor, Block6W4.factor, Block6W5.factor, Block6W6.factor, Block6W7.factor, Block6W8.factor, Block6W9.factor, Block6W10.factor, Block6W11.factor, Block6W12.factor]) =
    Polynomial.C 56623104 *
      decode (prod (Root6.factors.flatMap fun pair => List.replicate pair.2 pair.1))
  have expand : decode (prod [Block6W1.factor, Block6W2.factor, Block6W3.factor, Block6W4.factor, Block6W5.factor, Block6W6.factor, Block6W7.factor, Block6W8.factor, Block6W9.factor, Block6W10.factor, Block6W11.factor, Block6W12.factor]) =
      decode (prod [[1], [-1], [1], [2], [4], [-48], [-16], [1, 0, 4], [-1, 5, -6, 1], [-32], [-1, 2], [1, 6], [1, -1, 2], [1, -5, 6, 6], [36], [1, 0, 4], [1, -3, 9, 8, 60, -180, 36], [-8], [1, 6], [1, 6, 2], [1, -2, 40, -60, 60], [-1], [-1, -15, -160, -200, -300, 100], [1], [1, 30, 90, 20]]) := by
    simp only [prod_cons, block_factor_1, block_factor_2, block_factor_3, block_factor_4, block_factor_5, block_factor_6, block_factor_7, block_factor_8, block_factor_9, block_factor_10, block_factor_11, block_factor_12, prod_nil, mul_one, mul_assoc]
  rw [expand]
  have perm_blocks :
      ([[1], [-1], [1], [2], [4], [-48], [-16], [1, 0, 4], [-1, 5, -6, 1], [-32], [-1, 2], [1, 6], [1, -1, 2], [1, -5, 6, 6], [36], [1, 0, 4], [1, -3, 9, 8, 60, -180, 36], [-8], [1, 6], [1, 6, 2], [1, -2, 40, -60, 60], [-1], [-1, -15, -160, -200, -300, 100], [1], [1, 30, 90, 20]] : List Coeffs).Perm
        (([1, -1, 1, 2, 4, -48, -16, -32, 36, -8, -1, 1] : List ℤ).map (fun v => [v]) ++ [[-1, 5, -6, 1], [-1, 2], [1, -1, 2], [1, 6, 2], [1, 0, 4], [1, 0, 4], [1, 6], [1, 6], [1, -5, 6, 6], [1, 30, 90, 20], [1, -3, 9, 8, 60, -180, 36], [1, -2, 40, -60, 60], [-1, -15, -160, -200, -300, 100]]) := by decide
  have perm_display :
      (Root6.factors.flatMap fun pair => List.replicate pair.2 pair.1).Perm
        [[-1, 5, -6, 1], [-1, 2], [1, -1, 2], [1, 6, 2], [1, 0, 4], [1, 0, 4], [1, 6], [1, 6], [1, -5, 6, 6], [1, 30, 90, 20], [1, -3, 9, 8, 60, -180, 36], [1, -2, 40, -60, 60], [-1, -15, -160, -200, -300, 100]] := by decide
  rw [prod_decode_congr_perm perm_blocks, prod_decode_congr_perm perm_display, prod_decode_append,
    prod_constants]
  rfl

private theorem heval (w : ℕ) (hw : w < 2*6) (x : ℝ) :
    sourceBlock 6 (w+1) x 1 1 =
      Polynomial.eval₂ (Int.castRingHom ℝ) x (decode (factors w)) := by
  interval_cases w
  · exact Block6W1.standardized x
  · exact Block6W2.standardized x
  · exact Block6W3.standardized x
  · exact Block6W4.standardized x
  · exact Block6W5.standardized x
  · exact Block6W6.standardized x
  · exact Block6W7.standardized x
  · exact Block6W8.standardized x
  · exact Block6W9.standardized x
  · exact Block6W10.standardized x
  · exact Block6W11.standardized x
  · exact Block6W12.standardized x

private theorem horder (w : ℕ) (hw : w < 2*6) (A B C : ℝ) (hB : B ≠ 0) :
    sourceBlock 6 (w+1) A B C = B ^ orders w * sourceBlock 6 (w+1) (A*C/B^2) 1 1 := by
  interval_cases w
  · exact Block6W1.scaling A B C hB
  · exact Block6W2.scaling A B C hB
  · exact Block6W3.scaling A B C hB
  · exact Block6W4.scaling A B C hB
  · exact Block6W5.scaling A B C hB
  · exact Block6W6.scaling A B C hB
  · exact Block6W7.scaling A B C hB
  · exact Block6W8.scaling A B C hB
  · exact Block6W9.scaling A B C hB
  · exact Block6W10.scaling A B C hB
  · exact Block6W11.scaling A B C hB
  · exact Block6W12.scaling A B C hB

theorem determinant_shape (A B C : ℝ) (hB : B ≠ 0) :
    sourceDet 6 A B C = B ^ totalOrder 6 * Root6.g.eval (A*C/B^2) :=
  sourceDet_from_factors 6 Root6.gInt factors orders heval horder overall_factor (by rfl) A B C hB

theorem original_matrix_entry (A B C : ℝ)
    (i j : Sigma fun w : Fin (2*6) => Fin (blockSize 6 (w.val+1))) :
    orderedSourceMatrix 6 A B C i j =
      Quadratic.entry (blockRow 6 (i.1.val+1) i.2) (blockCol 6 (j.1.val+1) j.2) A B C := by
  apply orderedSourceMatrix_entry 6 A B C _ i j
  intro w
  fin_cases w
  · exact Block6W1.cols_size.trans Block6W1.rows_size.symm
  · exact Block6W2.cols_size.trans Block6W2.rows_size.symm
  · exact Block6W3.cols_size.trans Block6W3.rows_size.symm
  · exact Block6W4.cols_size.trans Block6W4.rows_size.symm
  · exact Block6W5.cols_size.trans Block6W5.rows_size.symm
  · exact Block6W6.cols_size.trans Block6W6.rows_size.symm
  · exact Block6W7.cols_size.trans Block6W7.rows_size.symm
  · exact Block6W8.cols_size.trans Block6W8.rows_size.symm
  · exact Block6W9.cols_size.trans Block6W9.rows_size.symm
  · exact Block6W10.cols_size.trans Block6W10.rows_size.symm
  · exact Block6W11.cols_size.trans Block6W11.rows_size.symm
  · exact Block6W12.cols_size.trans Block6W12.rows_size.symm

#print axioms determinant_shape

end PaperI.FiniteSlopes.Actual6
