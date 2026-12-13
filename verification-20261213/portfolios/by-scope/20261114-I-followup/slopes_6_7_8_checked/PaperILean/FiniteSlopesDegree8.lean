import PaperILean.FiniteSlopesProduct
import PaperILean.FiniteSlopesRoot8Data
import PaperILean.FiniteSlopesActual8W1
import PaperILean.FiniteSlopesActual8W2
import PaperILean.FiniteSlopesActual8W3
import PaperILean.FiniteSlopesActual8W4
import PaperILean.FiniteSlopesActual8W5
import PaperILean.FiniteSlopesActual8W6
import PaperILean.FiniteSlopesActual8W7
import PaperILean.FiniteSlopesActual8W8
import PaperILean.FiniteSlopesActual8W9
import PaperILean.FiniteSlopesActual8W10
import PaperILean.FiniteSlopesActual8W11
import PaperILean.FiniteSlopesActual8W12
import PaperILean.FiniteSlopesActual8W13
import PaperILean.FiniteSlopesActual8W14
import PaperILean.FiniteSlopesActual8W15
import PaperILean.FiniteSlopesActual8W16

namespace PaperI.FiniteSlopes.Actual8
open DetCertificate Polynomial

private noncomputable def factors : ℕ → Coeffs
  | 0 => Block8W1.factor
  | 1 => Block8W2.factor
  | 2 => Block8W3.factor
  | 3 => Block8W4.factor
  | 4 => Block8W5.factor
  | 5 => Block8W6.factor
  | 6 => Block8W7.factor
  | 7 => Block8W8.factor
  | 8 => Block8W9.factor
  | 9 => Block8W10.factor
  | 10 => Block8W11.factor
  | 11 => Block8W12.factor
  | 12 => Block8W13.factor
  | 13 => Block8W14.factor
  | 14 => Block8W15.factor
  | 15 => Block8W16.factor
  | _ => []

private noncomputable def orders : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 18
  | 9 => 30
  | 10 => 34
  | 11 => 34
  | 12 => 28
  | 13 => 23
  | 14 => 14
  | 15 => 8
  | _ => 0

private theorem block_factor_1 :
    decode Block8W1.factor = decode (prod [[1]]) :=
  same_sound (show same Block8W1.factor (prod [[1]]) = true from rfl)

private theorem block_factor_2 :
    decode Block8W2.factor = decode (prod [[-1]]) :=
  same_sound (show same Block8W2.factor (prod [[-1]]) = true from rfl)

private theorem block_factor_3 :
    decode Block8W3.factor = decode (prod [[1]]) :=
  same_sound (show same Block8W3.factor (prod [[1]]) = true from rfl)

private theorem block_factor_4 :
    decode Block8W4.factor = decode (prod [[2]]) :=
  same_sound (show same Block8W4.factor (prod [[2]]) = true from rfl)

private theorem block_factor_5 :
    decode Block8W5.factor = decode (prod [[4]]) :=
  same_sound (show same Block8W5.factor (prod [[4]]) = true from rfl)

private theorem block_factor_6 :
    decode Block8W6.factor = decode (prod [[-48]]) :=
  same_sound (show same Block8W6.factor (prod [[-48]]) = true from rfl)

private theorem block_factor_7 :
    decode Block8W7.factor = decode (prod [[576]]) :=
  same_sound (show same Block8W7.factor (prod [[576]]) = true from rfl)

private theorem block_factor_8 :
    decode Block8W8.factor = decode (prod [[-165888]]) :=
  same_sound (show same Block8W8.factor (prod [[-165888]]) = true from rfl)

private theorem block_factor_9 :
    decode Block8W9.factor = decode (prod [[-2304], [-1, 1], [-1, 1], [-1, 6, -9, 1], [1, -4, 6, 0, 9]]) :=
  same_sound (show same Block8W9.factor (prod [[-2304], [-1, 1], [-1, 1], [-1, 6, -9, 1], [1, -4, 6, 0, 9]]) = true from rfl)

private theorem block_factor_10 :
    decode Block8W10.factor = decode (prod [[768], [-1, 1], [1, 2], [-1, 3], [1, 3], [1, -3, 3, 2], [-1, 3, -18, 18], [1, -7, 15, -10, 10]]) :=
  same_sound (show same Block8W10.factor (prod [[768], [-1, 1], [1, 2], [-1, 3], [1, 3], [1, -3, 3, 2], [-1, 3, -18, 18], [1, -7, 15, -10, 10]]) = true from rfl)

private theorem block_factor_11 :
    decode Block8W11.factor = decode (prod [[-144], [1, -4, 6, 0, 9], [1, 8, 60, 0, 36], [-1, 9, -36, 75, -99, 45, -120, 900, -900, 100]]) :=
  same_sound (show same Block8W11.factor (prod [[-144], [1, -4, 6, 0, 9], [1, 8, 60, 0, 36], [-1, 9, -36, 75, -99, 45, -120, 900, -900, 100]]) = true from rfl)

private theorem block_factor_12 :
    decode Block8W12.factor = decode (prod [[-128], [1, 3], [1, 20, 30], [-1, 3, -18, 18], [1, 2, 15, -10, 10], [1, -6, 15, 70, -300, 300, 100]]) :=
  same_sound (show same Block8W12.factor (prod [[-128], [1, 3], [1, 20, 30], [-1, 3, -18, 18], [1, 2, 15, -10, 10], [1, -6, 15, 70, -300, 300, 100]]) = true from rfl)

private theorem block_factor_13 :
    decode Block8W13.factor = decode (prod [[100], [1, 8, 60, 0, 36], [1, 5, 45, 300, 1950, -3825, 10125, 0, 0, -17500, 2500]]) :=
  same_sound (show same Block8W13.factor (prod [[100], [1, 8, 60, 0, 36], [1, 5, 45, 300, 1950, -3825, 10125, 0, 0, -17500, 2500]]) = true from rfl)

private theorem block_factor_14 :
    decode Block8W14.factor = decode (prod [[-12], [1, 20, 30], [1, 15, 30, 5], [1, 3, 150, -35, 1050, -1050, 700]]) :=
  same_sound (show same Block8W14.factor (prod [[-12], [1, 20, 30], [1, 15, 30, 5], [1, 3, 150, -35, 1050, -1050, 700]]) = true from rfl)

private theorem block_factor_15 :
    decode Block8W15.factor = decode (prod [[-1], [-1, -35, -714, -3955, -11270, -7350, -4900, 1225]]) :=
  same_sound (show same Block8W15.factor (prod [[-1], [-1, -35, -714, -3955, -11270, -7350, -4900, 1225]]) = true from rfl)

private theorem block_factor_16 :
    decode Block8W16.factor = decode (prod [[1], [1, 56, 420, 560, 70]]) :=
  same_sound (show same Block8W16.factor (prod [[1], [1, 56, 420, 560, 70]]) = true from rfl)

private theorem overall_factor :
    decode (prod ((List.range (2*8)).map factors)) = Root8.gInt := by
  rw [Root8.gInt_eq_factor_list]
  change decode (prod [Block8W1.factor, Block8W2.factor, Block8W3.factor, Block8W4.factor, Block8W5.factor, Block8W6.factor, Block8W7.factor, Block8W8.factor, Block8W9.factor, Block8W10.factor, Block8W11.factor, Block8W12.factor, Block8W13.factor, Block8W14.factor, Block8W15.factor, Block8W16.factor]) =
    Polynomial.C 1436038493741642258841600 *
      decode (prod (Root8.factors.flatMap fun pair => List.replicate pair.2 pair.1))
  have expand : decode (prod [Block8W1.factor, Block8W2.factor, Block8W3.factor, Block8W4.factor, Block8W5.factor, Block8W6.factor, Block8W7.factor, Block8W8.factor, Block8W9.factor, Block8W10.factor, Block8W11.factor, Block8W12.factor, Block8W13.factor, Block8W14.factor, Block8W15.factor, Block8W16.factor]) =
      decode (prod [[1], [-1], [1], [2], [4], [-48], [576], [-165888], [-2304], [-1, 1], [-1, 1], [-1, 6, -9, 1], [1, -4, 6, 0, 9], [768], [-1, 1], [1, 2], [-1, 3], [1, 3], [1, -3, 3, 2], [-1, 3, -18, 18], [1, -7, 15, -10, 10], [-144], [1, -4, 6, 0, 9], [1, 8, 60, 0, 36], [-1, 9, -36, 75, -99, 45, -120, 900, -900, 100], [-128], [1, 3], [1, 20, 30], [-1, 3, -18, 18], [1, 2, 15, -10, 10], [1, -6, 15, 70, -300, 300, 100], [100], [1, 8, 60, 0, 36], [1, 5, 45, 300, 1950, -3825, 10125, 0, 0, -17500, 2500], [-12], [1, 20, 30], [1, 15, 30, 5], [1, 3, 150, -35, 1050, -1050, 700], [-1], [-1, -35, -714, -3955, -11270, -7350, -4900, 1225], [1], [1, 56, 420, 560, 70]]) := by
    simp only [prod_cons, block_factor_1, block_factor_2, block_factor_3, block_factor_4, block_factor_5, block_factor_6, block_factor_7, block_factor_8, block_factor_9, block_factor_10, block_factor_11, block_factor_12, block_factor_13, block_factor_14, block_factor_15, block_factor_16, prod_nil, mul_one, mul_assoc]
  rw [expand]
  have perm_blocks :
      ([[1], [-1], [1], [2], [4], [-48], [576], [-165888], [-2304], [-1, 1], [-1, 1], [-1, 6, -9, 1], [1, -4, 6, 0, 9], [768], [-1, 1], [1, 2], [-1, 3], [1, 3], [1, -3, 3, 2], [-1, 3, -18, 18], [1, -7, 15, -10, 10], [-144], [1, -4, 6, 0, 9], [1, 8, 60, 0, 36], [-1, 9, -36, 75, -99, 45, -120, 900, -900, 100], [-128], [1, 3], [1, 20, 30], [-1, 3, -18, 18], [1, 2, 15, -10, 10], [1, -6, 15, 70, -300, 300, 100], [100], [1, 8, 60, 0, 36], [1, 5, 45, 300, 1950, -3825, 10125, 0, 0, -17500, 2500], [-12], [1, 20, 30], [1, 15, 30, 5], [1, 3, 150, -35, 1050, -1050, 700], [-1], [-1, -35, -714, -3955, -11270, -7350, -4900, 1225], [1], [1, 56, 420, 560, 70]] : List Coeffs).Perm
        (([1, -1, 1, 2, 4, -48, 576, -165888, -2304, 768, -144, -128, 100, -12, -1, 1] : List ℤ).map (fun v => [v]) ++ [[-1, 6, -9, 1], [-1, 1], [-1, 1], [-1, 1], [1, 2], [1, -3, 3, 2], [-1, 3], [1, 3], [1, 3], [1, 15, 30, 5], [1, -4, 6, 0, 9], [1, -4, 6, 0, 9], [1, -7, 15, -10, 10], [1, 2, 15, -10, 10], [-1, 3, -18, 18], [-1, 3, -18, 18], [1, 20, 30], [1, 20, 30], [1, 8, 60, 0, 36], [1, 8, 60, 0, 36], [1, 56, 420, 560, 70], [-1, 9, -36, 75, -99, 45, -120, 900, -900, 100], [1, -6, 15, 70, -300, 300, 100], [1, 3, 150, -35, 1050, -1050, 700], [-1, -35, -714, -3955, -11270, -7350, -4900, 1225], [1, 5, 45, 300, 1950, -3825, 10125, 0, 0, -17500, 2500]]) := by decide
  have perm_display :
      (Root8.factors.flatMap fun pair => List.replicate pair.2 pair.1).Perm
        [[-1, 6, -9, 1], [-1, 1], [-1, 1], [-1, 1], [1, 2], [1, -3, 3, 2], [-1, 3], [1, 3], [1, 3], [1, 15, 30, 5], [1, -4, 6, 0, 9], [1, -4, 6, 0, 9], [1, -7, 15, -10, 10], [1, 2, 15, -10, 10], [-1, 3, -18, 18], [-1, 3, -18, 18], [1, 20, 30], [1, 20, 30], [1, 8, 60, 0, 36], [1, 8, 60, 0, 36], [1, 56, 420, 560, 70], [-1, 9, -36, 75, -99, 45, -120, 900, -900, 100], [1, -6, 15, 70, -300, 300, 100], [1, 3, 150, -35, 1050, -1050, 700], [-1, -35, -714, -3955, -11270, -7350, -4900, 1225], [1, 5, 45, 300, 1950, -3825, 10125, 0, 0, -17500, 2500]] := by decide
  rw [prod_decode_congr_perm perm_blocks, prod_decode_congr_perm perm_display, prod_decode_append,
    prod_constants]
  rfl

private theorem heval (w : ℕ) (hw : w < 2*8) (x : ℝ) :
    sourceBlock 8 (w+1) x 1 1 =
      Polynomial.eval₂ (Int.castRingHom ℝ) x (decode (factors w)) := by
  interval_cases w
  · exact Block8W1.standardized x
  · exact Block8W2.standardized x
  · exact Block8W3.standardized x
  · exact Block8W4.standardized x
  · exact Block8W5.standardized x
  · exact Block8W6.standardized x
  · exact Block8W7.standardized x
  · exact Block8W8.standardized x
  · exact Block8W9.standardized x
  · exact Block8W10.standardized x
  · exact Block8W11.standardized x
  · exact Block8W12.standardized x
  · exact Block8W13.standardized x
  · exact Block8W14.standardized x
  · exact Block8W15.standardized x
  · exact Block8W16.standardized x

private theorem horder (w : ℕ) (hw : w < 2*8) (A B C : ℝ) (hB : B ≠ 0) :
    sourceBlock 8 (w+1) A B C = B ^ orders w * sourceBlock 8 (w+1) (A*C/B^2) 1 1 := by
  interval_cases w
  · exact Block8W1.scaling A B C hB
  · exact Block8W2.scaling A B C hB
  · exact Block8W3.scaling A B C hB
  · exact Block8W4.scaling A B C hB
  · exact Block8W5.scaling A B C hB
  · exact Block8W6.scaling A B C hB
  · exact Block8W7.scaling A B C hB
  · exact Block8W8.scaling A B C hB
  · exact Block8W9.scaling A B C hB
  · exact Block8W10.scaling A B C hB
  · exact Block8W11.scaling A B C hB
  · exact Block8W12.scaling A B C hB
  · exact Block8W13.scaling A B C hB
  · exact Block8W14.scaling A B C hB
  · exact Block8W15.scaling A B C hB
  · exact Block8W16.scaling A B C hB

theorem determinant_shape (A B C : ℝ) (hB : B ≠ 0) :
    sourceDet 8 A B C = B ^ totalOrder 8 * Root8.g.eval (A*C/B^2) :=
  sourceDet_from_factors 8 Root8.gInt factors orders heval horder overall_factor (by rfl) A B C hB

theorem original_matrix_entry (A B C : ℝ)
    (i j : Sigma fun w : Fin (2*8) => Fin (blockSize 8 (w.val+1))) :
    orderedSourceMatrix 8 A B C i j =
      Quadratic.entry (blockRow 8 (i.1.val+1) i.2) (blockCol 8 (j.1.val+1) j.2) A B C := by
  apply orderedSourceMatrix_entry 8 A B C _ i j
  intro w
  fin_cases w
  · exact Block8W1.cols_size.trans Block8W1.rows_size.symm
  · exact Block8W2.cols_size.trans Block8W2.rows_size.symm
  · exact Block8W3.cols_size.trans Block8W3.rows_size.symm
  · exact Block8W4.cols_size.trans Block8W4.rows_size.symm
  · exact Block8W5.cols_size.trans Block8W5.rows_size.symm
  · exact Block8W6.cols_size.trans Block8W6.rows_size.symm
  · exact Block8W7.cols_size.trans Block8W7.rows_size.symm
  · exact Block8W8.cols_size.trans Block8W8.rows_size.symm
  · exact Block8W9.cols_size.trans Block8W9.rows_size.symm
  · exact Block8W10.cols_size.trans Block8W10.rows_size.symm
  · exact Block8W11.cols_size.trans Block8W11.rows_size.symm
  · exact Block8W12.cols_size.trans Block8W12.rows_size.symm
  · exact Block8W13.cols_size.trans Block8W13.rows_size.symm
  · exact Block8W14.cols_size.trans Block8W14.rows_size.symm
  · exact Block8W15.cols_size.trans Block8W15.rows_size.symm
  · exact Block8W16.cols_size.trans Block8W16.rows_size.symm

#print axioms determinant_shape

end PaperI.FiniteSlopes.Actual8
