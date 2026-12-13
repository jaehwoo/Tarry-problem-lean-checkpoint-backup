import PaperILean.FiniteSlopesProduct
import PaperILean.FiniteSlopesRoot7Data
import PaperILean.FiniteSlopesActual7W1
import PaperILean.FiniteSlopesActual7W2
import PaperILean.FiniteSlopesActual7W3
import PaperILean.FiniteSlopesActual7W4
import PaperILean.FiniteSlopesActual7W5
import PaperILean.FiniteSlopesActual7W6
import PaperILean.FiniteSlopesActual7W7
import PaperILean.FiniteSlopesActual7W8
import PaperILean.FiniteSlopesActual7W9
import PaperILean.FiniteSlopesActual7W10
import PaperILean.FiniteSlopesActual7W11
import PaperILean.FiniteSlopesActual7W12
import PaperILean.FiniteSlopesActual7W13
import PaperILean.FiniteSlopesActual7W14

namespace PaperI.FiniteSlopes.Actual7
open DetCertificate Polynomial

private noncomputable def factors : ℕ → Coeffs
  | 0 => Block7W1.factor
  | 1 => Block7W2.factor
  | 2 => Block7W3.factor
  | 3 => Block7W4.factor
  | 4 => Block7W5.factor
  | 5 => Block7W6.factor
  | 6 => Block7W7.factor
  | 7 => Block7W8.factor
  | 8 => Block7W9.factor
  | 9 => Block7W10.factor
  | 10 => Block7W11.factor
  | 11 => Block7W12.factor
  | 12 => Block7W13.factor
  | 13 => Block7W14.factor
  | _ => []

private noncomputable def orders : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 14
  | 8 => 22
  | 9 => 25
  | 10 => 22
  | 11 => 19
  | 12 => 12
  | 13 => 7
  | _ => 0

private theorem block_factor_1 :
    decode Block7W1.factor = decode (prod [[1]]) :=
  same_sound (show same Block7W1.factor (prod [[1]]) = true from rfl)

private theorem block_factor_2 :
    decode Block7W2.factor = decode (prod [[-1]]) :=
  same_sound (show same Block7W2.factor (prod [[-1]]) = true from rfl)

private theorem block_factor_3 :
    decode Block7W3.factor = decode (prod [[1]]) :=
  same_sound (show same Block7W3.factor (prod [[1]]) = true from rfl)

private theorem block_factor_4 :
    decode Block7W4.factor = decode (prod [[2]]) :=
  same_sound (show same Block7W4.factor (prod [[2]]) = true from rfl)

private theorem block_factor_5 :
    decode Block7W5.factor = decode (prod [[4]]) :=
  same_sound (show same Block7W5.factor (prod [[4]]) = true from rfl)

private theorem block_factor_6 :
    decode Block7W6.factor = decode (prod [[-48]]) :=
  same_sound (show same Block7W6.factor (prod [[-48]]) = true from rfl)

private theorem block_factor_7 :
    decode Block7W7.factor = decode (prod [[-576]]) :=
  same_sound (show same Block7W7.factor (prod [[-576]]) = true from rfl)

private theorem block_factor_8 :
    decode Block7W8.factor = decode (prod [[192], [1, 1], [-1, 2], [1, -4, 2], [1, -3, 6]]) :=
  same_sound (show same Block7W8.factor (prod [[192], [1, 1], [-1, 2], [1, -4, 2], [1, -3, 6]]) = true from rfl)

private theorem block_factor_9 :
    decode Block7W9.factor = decode (prod [[-64], [1, -3, 1], [-1, -3, -18, 9], [1, -8, 24, -32, 20, 0, 16]]) :=
  same_sound (show same Block7W9.factor (prod [[-64], [1, -3, 1], [-1, -3, -18, 9], [1, -8, 24, -32, 20, 0, 16]]) = true from rfl)

private theorem block_factor_10 :
    decode Block7W10.factor = decode (prod [[72], [1, 1], [1, -3, 6], [1, 12, 6], [-1, 0, -6, 4], [-1, 6, -12, -20, 60]]) :=
  same_sound (show same Block7W10.factor (prod [[72], [1, 1], [1, -3, 6], [1, 12, 6], [-1, 0, -6, 4], [-1, 6, -12, -20, 60]]) = true from rfl)

private theorem block_factor_11 :
    decode Block7W11.factor = decode (prod [[-64], [-1, -3, -18, 9], [1, 0, 16, 64, 360, -1280, 1600, 0, 400]]) :=
  same_sound (show same Block7W11.factor (prod [[-64], [-1, -3, -18, 9], [1, 0, 16, 64, 360, -1280, 1600, 0, 400]]) = true from rfl)

private theorem block_factor_12 :
    decode Block7W12.factor = decode (prod [[10], [1, 12, 6], [1, 10, 10], [-1, 0, -80, 100, -300, 200]]) :=
  same_sound (show same Block7W12.factor (prod [[10], [1, 12, 6], [1, 10, 10], [-1, 0, -80, 100, -300, 200]]) = true from rfl)

private theorem block_factor_13 :
    decode Block7W13.factor = decode (prod [[1], [1, 24, 360, 1120, 2100, 0, 400]]) :=
  same_sound (show same Block7W13.factor (prod [[1], [1, 24, 360, 1120, 2100, 0, 400]]) = true from rfl)

private theorem block_factor_14 :
    decode Block7W14.factor = decode (prod [[1], [1, 42, 210, 140]]) :=
  same_sound (show same Block7W14.factor (prod [[1], [1, 42, 210, 140]]) = true from rfl)

private theorem overall_factor :
    decode (prod ((List.range (2*7)).map factors)) = Root7.gInt := by
  rw [Root7.gInt_eq_factor_list]
  change decode (prod [Block7W1.factor, Block7W2.factor, Block7W3.factor, Block7W4.factor, Block7W5.factor, Block7W6.factor, Block7W7.factor, Block7W8.factor, Block7W9.factor, Block7W10.factor, Block7W11.factor, Block7W12.factor, Block7W13.factor, Block7W14.factor]) =
    Polynomial.C (-125241246351360) *
      decode (prod (Root7.factors.flatMap fun pair => List.replicate pair.2 pair.1))
  have expand : decode (prod [Block7W1.factor, Block7W2.factor, Block7W3.factor, Block7W4.factor, Block7W5.factor, Block7W6.factor, Block7W7.factor, Block7W8.factor, Block7W9.factor, Block7W10.factor, Block7W11.factor, Block7W12.factor, Block7W13.factor, Block7W14.factor]) =
      decode (prod [[1], [-1], [1], [2], [4], [-48], [-576], [192], [1, 1], [-1, 2], [1, -4, 2], [1, -3, 6], [-64], [1, -3, 1], [-1, -3, -18, 9], [1, -8, 24, -32, 20, 0, 16], [72], [1, 1], [1, -3, 6], [1, 12, 6], [-1, 0, -6, 4], [-1, 6, -12, -20, 60], [-64], [-1, -3, -18, 9], [1, 0, 16, 64, 360, -1280, 1600, 0, 400], [10], [1, 12, 6], [1, 10, 10], [-1, 0, -80, 100, -300, 200], [1], [1, 24, 360, 1120, 2100, 0, 400], [1], [1, 42, 210, 140]]) := by
    simp only [prod_cons, block_factor_1, block_factor_2, block_factor_3, block_factor_4, block_factor_5, block_factor_6, block_factor_7, block_factor_8, block_factor_9, block_factor_10, block_factor_11, block_factor_12, block_factor_13, block_factor_14, prod_nil, mul_one, mul_assoc]
  rw [expand]
  have perm_blocks :
      ([[1], [-1], [1], [2], [4], [-48], [-576], [192], [1, 1], [-1, 2], [1, -4, 2], [1, -3, 6], [-64], [1, -3, 1], [-1, -3, -18, 9], [1, -8, 24, -32, 20, 0, 16], [72], [1, 1], [1, -3, 6], [1, 12, 6], [-1, 0, -6, 4], [-1, 6, -12, -20, 60], [-64], [-1, -3, -18, 9], [1, 0, 16, 64, 360, -1280, 1600, 0, 400], [10], [1, 12, 6], [1, 10, 10], [-1, 0, -80, 100, -300, 200], [1], [1, 24, 360, 1120, 2100, 0, 400], [1], [1, 42, 210, 140]] : List Coeffs).Perm
        (([1, -1, 1, 2, 4, -48, -576, 192, -64, 72, -64, 10, 1, 1] : List ℤ).map (fun v => [v]) ++ [[1, -3, 1], [1, 1], [1, 1], [1, -4, 2], [-1, 2], [-1, 0, -6, 4], [1, -3, 6], [1, -3, 6], [1, 12, 6], [1, 12, 6], [-1, -3, -18, 9], [-1, -3, -18, 9], [1, 10, 10], [1, -8, 24, -32, 20, 0, 16], [-1, 6, -12, -20, 60], [1, 42, 210, 140], [-1, 0, -80, 100, -300, 200], [1, 0, 16, 64, 360, -1280, 1600, 0, 400], [1, 24, 360, 1120, 2100, 0, 400]]) := by decide
  have perm_display :
      (Root7.factors.flatMap fun pair => List.replicate pair.2 pair.1).Perm
        [[1, -3, 1], [1, 1], [1, 1], [1, -4, 2], [-1, 2], [-1, 0, -6, 4], [1, -3, 6], [1, -3, 6], [1, 12, 6], [1, 12, 6], [-1, -3, -18, 9], [-1, -3, -18, 9], [1, 10, 10], [1, -8, 24, -32, 20, 0, 16], [-1, 6, -12, -20, 60], [1, 42, 210, 140], [-1, 0, -80, 100, -300, 200], [1, 0, 16, 64, 360, -1280, 1600, 0, 400], [1, 24, 360, 1120, 2100, 0, 400]] := by decide
  rw [prod_decode_congr_perm perm_blocks, prod_decode_congr_perm perm_display, prod_decode_append,
    prod_constants]
  rfl

private theorem heval (w : ℕ) (hw : w < 2*7) (x : ℝ) :
    sourceBlock 7 (w+1) x 1 1 =
      Polynomial.eval₂ (Int.castRingHom ℝ) x (decode (factors w)) := by
  interval_cases w
  · exact Block7W1.standardized x
  · exact Block7W2.standardized x
  · exact Block7W3.standardized x
  · exact Block7W4.standardized x
  · exact Block7W5.standardized x
  · exact Block7W6.standardized x
  · exact Block7W7.standardized x
  · exact Block7W8.standardized x
  · exact Block7W9.standardized x
  · exact Block7W10.standardized x
  · exact Block7W11.standardized x
  · exact Block7W12.standardized x
  · exact Block7W13.standardized x
  · exact Block7W14.standardized x

private theorem horder (w : ℕ) (hw : w < 2*7) (A B C : ℝ) (hB : B ≠ 0) :
    sourceBlock 7 (w+1) A B C = B ^ orders w * sourceBlock 7 (w+1) (A*C/B^2) 1 1 := by
  interval_cases w
  · exact Block7W1.scaling A B C hB
  · exact Block7W2.scaling A B C hB
  · exact Block7W3.scaling A B C hB
  · exact Block7W4.scaling A B C hB
  · exact Block7W5.scaling A B C hB
  · exact Block7W6.scaling A B C hB
  · exact Block7W7.scaling A B C hB
  · exact Block7W8.scaling A B C hB
  · exact Block7W9.scaling A B C hB
  · exact Block7W10.scaling A B C hB
  · exact Block7W11.scaling A B C hB
  · exact Block7W12.scaling A B C hB
  · exact Block7W13.scaling A B C hB
  · exact Block7W14.scaling A B C hB

theorem determinant_shape (A B C : ℝ) (hB : B ≠ 0) :
    sourceDet 7 A B C = B ^ totalOrder 7 * Root7.g.eval (A*C/B^2) :=
  sourceDet_from_factors 7 Root7.gInt factors orders heval horder overall_factor (by rfl) A B C hB

theorem original_matrix_entry (A B C : ℝ)
    (i j : Sigma fun w : Fin (2*7) => Fin (blockSize 7 (w.val+1))) :
    orderedSourceMatrix 7 A B C i j =
      Quadratic.entry (blockRow 7 (i.1.val+1) i.2) (blockCol 7 (j.1.val+1) j.2) A B C := by
  apply orderedSourceMatrix_entry 7 A B C _ i j
  intro w
  fin_cases w
  · exact Block7W1.cols_size.trans Block7W1.rows_size.symm
  · exact Block7W2.cols_size.trans Block7W2.rows_size.symm
  · exact Block7W3.cols_size.trans Block7W3.rows_size.symm
  · exact Block7W4.cols_size.trans Block7W4.rows_size.symm
  · exact Block7W5.cols_size.trans Block7W5.rows_size.symm
  · exact Block7W6.cols_size.trans Block7W6.rows_size.symm
  · exact Block7W7.cols_size.trans Block7W7.rows_size.symm
  · exact Block7W8.cols_size.trans Block7W8.rows_size.symm
  · exact Block7W9.cols_size.trans Block7W9.rows_size.symm
  · exact Block7W10.cols_size.trans Block7W10.rows_size.symm
  · exact Block7W11.cols_size.trans Block7W11.rows_size.symm
  · exact Block7W12.cols_size.trans Block7W12.rows_size.symm
  · exact Block7W13.cols_size.trans Block7W13.rows_size.symm
  · exact Block7W14.cols_size.trans Block7W14.rows_size.symm

#print axioms determinant_shape

end PaperI.FiniteSlopes.Actual7
