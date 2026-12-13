import PaperILean.FiniteSlopesProduct
import PaperILean.FiniteSlopesRoot9Data
import PaperILean.FiniteSlopesActual9W1
import PaperILean.FiniteSlopesActual9W2
import PaperILean.FiniteSlopesActual9W3
import PaperILean.FiniteSlopesActual9W4
import PaperILean.FiniteSlopesActual9W5
import PaperILean.FiniteSlopesActual9W6
import PaperILean.FiniteSlopesActual9W7
import PaperILean.FiniteSlopesActual9W8
import PaperILean.FiniteSlopesActual9W9
import PaperILean.FiniteSlopesActual9W10
import PaperILean.FiniteSlopesActual9W11
import PaperILean.FiniteSlopesActual9W12
import PaperILean.FiniteSlopesActual9W13
import PaperILean.FiniteSlopesActual9W14
import PaperILean.FiniteSlopesActual9W15
import PaperILean.FiniteSlopesActual9W16
import PaperILean.FiniteSlopesActual9W17
import PaperILean.FiniteSlopesActual9W18

namespace PaperI.FiniteSlopes.Actual9
open DetCertificate Polynomial

private noncomputable def factors : ℕ → Coeffs
  | 0 => Block9W1.factor
  | 1 => Block9W2.factor
  | 2 => Block9W3.factor
  | 3 => Block9W4.factor
  | 4 => Block9W5.factor
  | 5 => Block9W6.factor
  | 6 => Block9W7.factor
  | 7 => Block9W8.factor
  | 8 => Block9W9.factor
  | 9 => Block9W10.factor
  | 10 => Block9W11.factor
  | 11 => Block9W12.factor
  | 12 => Block9W13.factor
  | 13 => Block9W14.factor
  | 14 => Block9W15.factor
  | 15 => Block9W16.factor
  | 16 => Block9W17.factor
  | 17 => Block9W18.factor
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
  | 8 => 0
  | 9 => 23
  | 10 => 38
  | 11 => 46
  | 12 => 46
  | 13 => 43
  | 14 => 34
  | 15 => 27
  | 16 => 16
  | 17 => 9
  | _ => 0

private theorem block_factor_1 :
    decode Block9W1.factor = decode (prod [[1]]) :=
  same_sound (show same Block9W1.factor (prod [[1]]) = true from rfl)

private theorem block_factor_2 :
    decode Block9W2.factor = decode (prod [[-1]]) :=
  same_sound (show same Block9W2.factor (prod [[-1]]) = true from rfl)

private theorem block_factor_3 :
    decode Block9W3.factor = decode (prod [[1]]) :=
  same_sound (show same Block9W3.factor (prod [[1]]) = true from rfl)

private theorem block_factor_4 :
    decode Block9W4.factor = decode (prod [[2]]) :=
  same_sound (show same Block9W4.factor (prod [[2]]) = true from rfl)

private theorem block_factor_5 :
    decode Block9W5.factor = decode (prod [[4]]) :=
  same_sound (show same Block9W5.factor (prod [[4]]) = true from rfl)

private theorem block_factor_6 :
    decode Block9W6.factor = decode (prod [[-48]]) :=
  same_sound (show same Block9W6.factor (prod [[-48]]) = true from rfl)

private theorem block_factor_7 :
    decode Block9W7.factor = decode (prod [[576]]) :=
  same_sound (show same Block9W7.factor (prod [[576]]) = true from rfl)

private theorem block_factor_8 :
    decode Block9W8.factor = decode (prod [[-165888]]) :=
  same_sound (show same Block9W8.factor (prod [[-165888]]) = true from rfl)

private theorem block_factor_9 :
    decode Block9W9.factor = decode (prod [[-47775744]]) :=
  same_sound (show same Block9W9.factor (prod [[-47775744]]) = true from rfl)

private theorem block_factor_10 :
    decode Block9W10.factor = decode (prod [[663552], [-1, 2], [1, -3, 1], [1, -1, 2], [1, -5, 5], [1, -5, 6, 6]]) :=
  same_sound (show same Block9W10.factor (prod [[663552], [-1, 2], [1, -3, 1], [1, -1, 2], [1, -5, 5], [1, -5, 6, 6]]) = true from rfl)

private theorem block_factor_11 :
    decode Block9W11.factor = decode (prod [[-9216], [1, 0, 4], [-1, 5, -6, 1], [1, -3, 9, 8, 60, -180, 36], [1, -12, 58, -144, 195, -140, 50, 0, 25]]) :=
  same_sound (show same Block9W11.factor (prod [[-9216], [1, 0, 4], [-1, 5, -6, 1], [1, -3, 9, 8, 60, -180, 36], [1, -12, 58, -144, 195, -140, 50, 0, 25]]) = true from rfl)

private theorem block_factor_12 :
    decode Block9W12.factor = decode (prod [[1728], [1, 6], [1, -1, 2], [1, 6, 2], [1, -5, 6, 6], [-1, 3, -6, -5, 15], [1, -2, 40, -60, 60], [1, -9, 30, -45, 75, -150, 50]]) :=
  same_sound (show same Block9W12.factor (prod [[1728], [1, 6], [1, -1, 2], [1, 6, 2], [1, -5, 6, 6], [-1, 3, -6, -5, 15], [1, -2, 40, -60, 60], [1, -9, 30, -45, 75, -150, 50]]) = true from rfl)

private theorem block_factor_13 :
    decode Block9W13.factor = decode (prod [[-256], [-1, -15, -160, -200, -300, 100], [1, -3, 9, 8, 60, -180, 36], [1, -8, 36, -80, 170, 0, 800, -11200, 32625, -35000, 17500, 0, 2500]]) :=
  same_sound (show same Block9W13.factor (prod [[-256], [-1, -15, -160, -200, -300, 100], [1, -3, 9, 8, 60, -180, 36], [1, -8, 36, -80, 170, 0, 800, -11200, 32625, -35000, 17500, 0, 2500]]) = true from rfl)

private theorem block_factor_14 :
    decode Block9W14.factor = decode (prod [[200], [1, 6, 2], [1, 30, 90, 20], [1, -2, 40, -60, 60], [-1, -5, -35, 0, -50, 25], [-1, 5, -15, -200, 900, -1575, 0, 1750]]) :=
  same_sound (show same Block9W14.factor (prod [[200], [1, 6, 2], [1, 30, 90, 20], [1, -2, 40, -60, 60], [-1, -5, -35, 0, -50, 25], [-1, 5, -15, -200, 900, -1575, 0, 1750]]) = true from rfl)

private theorem block_factor_15 :
    decode Block9W15.factor = decode (prod [[-144], [-1, -15, -160, -200, -300, 100], [1, 12, 126, 1120, 9045, 4500, 57050, 58800, 15750, -245000, 367500, 0, 30625]]) :=
  same_sound (show same Block9W15.factor (prod [[-144], [-1, -15, -160, -200, -300, 100], [1, 12, 126, 1120, 9045, 4500, 57050, 58800, 15750, -245000, 367500, 0, 30625]]) = true from rfl)

private theorem block_factor_16 :
    decode Block9W16.factor = decode (prod [[14], [1, 30, 90, 20], [1, 21, 70, 35], [-1, -7, -266, -385, -3430, 2450, -4900, 2450]]) :=
  same_sound (show same Block9W16.factor (prod [[14], [1, 30, 90, 20], [1, 21, 70, 35], [-1, -7, -266, -385, -3430, 2450, -4900, 2450]]) = true from rfl)

private theorem block_factor_17 :
    decode Block9W17.factor = decode (prod [[1], [1, 48, 1288, 10976, 46620, 70560, 58800, 0, 4900]]) :=
  same_sound (show same Block9W17.factor (prod [[1], [1, 48, 1288, 10976, 46620, 70560, 58800, 0, 4900]]) = true from rfl)

private theorem block_factor_18 :
    decode Block9W18.factor = decode (prod [[1], [1, 72, 756, 1680, 630]]) :=
  same_sound (show same Block9W18.factor (prod [[1], [1, 72, 756, 1680, 630]]) = true from rfl)

private theorem overall_factor :
    decode (prod ((List.range (2*9)).map factors)) = Root9.gInt := by
  rw [Root9.gInt_eq_factor_list]
  change decode (prod [Block9W1.factor, Block9W2.factor, Block9W3.factor, Block9W4.factor, Block9W5.factor, Block9W6.factor, Block9W7.factor, Block9W8.factor, Block9W9.factor, Block9W10.factor, Block9W11.factor, Block9W12.factor, Block9W13.factor, Block9W14.factor, Block9W15.factor, Block9W16.factor, Block9W17.factor, Block9W18.factor]) =
    Polynomial.C (-1912043609692567320810203199468837273600) *
      decode (prod (Root9.factors.flatMap fun pair => List.replicate pair.2 pair.1))
  have expand : decode (prod [Block9W1.factor, Block9W2.factor, Block9W3.factor, Block9W4.factor, Block9W5.factor, Block9W6.factor, Block9W7.factor, Block9W8.factor, Block9W9.factor, Block9W10.factor, Block9W11.factor, Block9W12.factor, Block9W13.factor, Block9W14.factor, Block9W15.factor, Block9W16.factor, Block9W17.factor, Block9W18.factor]) =
      decode (prod [[1], [-1], [1], [2], [4], [-48], [576], [-165888], [-47775744], [663552], [-1, 2], [1, -3, 1], [1, -1, 2], [1, -5, 5], [1, -5, 6, 6], [-9216], [1, 0, 4], [-1, 5, -6, 1], [1, -3, 9, 8, 60, -180, 36], [1, -12, 58, -144, 195, -140, 50, 0, 25], [1728], [1, 6], [1, -1, 2], [1, 6, 2], [1, -5, 6, 6], [-1, 3, -6, -5, 15], [1, -2, 40, -60, 60], [1, -9, 30, -45, 75, -150, 50], [-256], [-1, -15, -160, -200, -300, 100], [1, -3, 9, 8, 60, -180, 36], [1, -8, 36, -80, 170, 0, 800, -11200, 32625, -35000, 17500, 0, 2500], [200], [1, 6, 2], [1, 30, 90, 20], [1, -2, 40, -60, 60], [-1, -5, -35, 0, -50, 25], [-1, 5, -15, -200, 900, -1575, 0, 1750], [-144], [-1, -15, -160, -200, -300, 100], [1, 12, 126, 1120, 9045, 4500, 57050, 58800, 15750, -245000, 367500, 0, 30625], [14], [1, 30, 90, 20], [1, 21, 70, 35], [-1, -7, -266, -385, -3430, 2450, -4900, 2450], [1], [1, 48, 1288, 10976, 46620, 70560, 58800, 0, 4900], [1], [1, 72, 756, 1680, 630]]) := by
    simp only [prod_cons, block_factor_1, block_factor_2, block_factor_3, block_factor_4, block_factor_5, block_factor_6, block_factor_7, block_factor_8, block_factor_9, block_factor_10, block_factor_11, block_factor_12, block_factor_13, block_factor_14, block_factor_15, block_factor_16, block_factor_17, block_factor_18, prod_nil, mul_one, mul_assoc]
  rw [expand]
  have perm_blocks :
      ([[1], [-1], [1], [2], [4], [-48], [576], [-165888], [-47775744], [663552], [-1, 2], [1, -3, 1], [1, -1, 2], [1, -5, 5], [1, -5, 6, 6], [-9216], [1, 0, 4], [-1, 5, -6, 1], [1, -3, 9, 8, 60, -180, 36], [1, -12, 58, -144, 195, -140, 50, 0, 25], [1728], [1, 6], [1, -1, 2], [1, 6, 2], [1, -5, 6, 6], [-1, 3, -6, -5, 15], [1, -2, 40, -60, 60], [1, -9, 30, -45, 75, -150, 50], [-256], [-1, -15, -160, -200, -300, 100], [1, -3, 9, 8, 60, -180, 36], [1, -8, 36, -80, 170, 0, 800, -11200, 32625, -35000, 17500, 0, 2500], [200], [1, 6, 2], [1, 30, 90, 20], [1, -2, 40, -60, 60], [-1, -5, -35, 0, -50, 25], [-1, 5, -15, -200, 900, -1575, 0, 1750], [-144], [-1, -15, -160, -200, -300, 100], [1, 12, 126, 1120, 9045, 4500, 57050, 58800, 15750, -245000, 367500, 0, 30625], [14], [1, 30, 90, 20], [1, 21, 70, 35], [-1, -7, -266, -385, -3430, 2450, -4900, 2450], [1], [1, 48, 1288, 10976, 46620, 70560, 58800, 0, 4900], [1], [1, 72, 756, 1680, 630]] : List Coeffs).Perm
        (([1, -1, 1, 2, 4, -48, 576, -165888, -47775744, 663552, -9216, 1728, -256, 200, -144, 14, 1, 1] : List ℤ).map (fun v => [v]) ++ [[-1, 5, -6, 1], [1, -3, 1], [-1, 2], [1, -1, 2], [1, -1, 2], [1, 6, 2], [1, 6, 2], [1, 0, 4], [1, -5, 5], [1, 6], [1, -5, 6, 6], [1, -5, 6, 6], [-1, 3, -6, -5, 15], [1, 30, 90, 20], [1, 30, 90, 20], [-1, -5, -35, 0, -50, 25], [1, -12, 58, -144, 195, -140, 50, 0, 25], [1, 21, 70, 35], [1, -3, 9, 8, 60, -180, 36], [1, -3, 9, 8, 60, -180, 36], [1, -9, 30, -45, 75, -150, 50], [1, -2, 40, -60, 60], [1, -2, 40, -60, 60], [-1, -15, -160, -200, -300, 100], [-1, -15, -160, -200, -300, 100], [1, 72, 756, 1680, 630], [-1, 5, -15, -200, 900, -1575, 0, 1750], [-1, -7, -266, -385, -3430, 2450, -4900, 2450], [1, -8, 36, -80, 170, 0, 800, -11200, 32625, -35000, 17500, 0, 2500], [1, 48, 1288, 10976, 46620, 70560, 58800, 0, 4900], [1, 12, 126, 1120, 9045, 4500, 57050, 58800, 15750, -245000, 367500, 0, 30625]]) := by decide
  have perm_display :
      (Root9.factors.flatMap fun pair => List.replicate pair.2 pair.1).Perm
        [[-1, 5, -6, 1], [1, -3, 1], [-1, 2], [1, -1, 2], [1, -1, 2], [1, 6, 2], [1, 6, 2], [1, 0, 4], [1, -5, 5], [1, 6], [1, -5, 6, 6], [1, -5, 6, 6], [-1, 3, -6, -5, 15], [1, 30, 90, 20], [1, 30, 90, 20], [-1, -5, -35, 0, -50, 25], [1, -12, 58, -144, 195, -140, 50, 0, 25], [1, 21, 70, 35], [1, -3, 9, 8, 60, -180, 36], [1, -3, 9, 8, 60, -180, 36], [1, -9, 30, -45, 75, -150, 50], [1, -2, 40, -60, 60], [1, -2, 40, -60, 60], [-1, -15, -160, -200, -300, 100], [-1, -15, -160, -200, -300, 100], [1, 72, 756, 1680, 630], [-1, 5, -15, -200, 900, -1575, 0, 1750], [-1, -7, -266, -385, -3430, 2450, -4900, 2450], [1, -8, 36, -80, 170, 0, 800, -11200, 32625, -35000, 17500, 0, 2500], [1, 48, 1288, 10976, 46620, 70560, 58800, 0, 4900], [1, 12, 126, 1120, 9045, 4500, 57050, 58800, 15750, -245000, 367500, 0, 30625]] := by decide
  rw [prod_decode_congr_perm perm_blocks, prod_decode_congr_perm perm_display, prod_decode_append,
    prod_constants]
  rfl

private theorem heval (w : ℕ) (hw : w < 2*9) (x : ℝ) :
    sourceBlock 9 (w+1) x 1 1 =
      Polynomial.eval₂ (Int.castRingHom ℝ) x (decode (factors w)) := by
  interval_cases w
  · exact Block9W1.standardized x
  · exact Block9W2.standardized x
  · exact Block9W3.standardized x
  · exact Block9W4.standardized x
  · exact Block9W5.standardized x
  · exact Block9W6.standardized x
  · exact Block9W7.standardized x
  · exact Block9W8.standardized x
  · exact Block9W9.standardized x
  · exact Block9W10.standardized x
  · exact Block9W11.standardized x
  · exact Block9W12.standardized x
  · exact Block9W13.standardized x
  · exact Block9W14.standardized x
  · exact Block9W15.standardized x
  · exact Block9W16.standardized x
  · exact Block9W17.standardized x
  · exact Block9W18.standardized x

private theorem horder (w : ℕ) (hw : w < 2*9) (A B C : ℝ) (hB : B ≠ 0) :
    sourceBlock 9 (w+1) A B C = B ^ orders w * sourceBlock 9 (w+1) (A*C/B^2) 1 1 := by
  interval_cases w
  · exact Block9W1.scaling A B C hB
  · exact Block9W2.scaling A B C hB
  · exact Block9W3.scaling A B C hB
  · exact Block9W4.scaling A B C hB
  · exact Block9W5.scaling A B C hB
  · exact Block9W6.scaling A B C hB
  · exact Block9W7.scaling A B C hB
  · exact Block9W8.scaling A B C hB
  · exact Block9W9.scaling A B C hB
  · exact Block9W10.scaling A B C hB
  · exact Block9W11.scaling A B C hB
  · exact Block9W12.scaling A B C hB
  · exact Block9W13.scaling A B C hB
  · exact Block9W14.scaling A B C hB
  · exact Block9W15.scaling A B C hB
  · exact Block9W16.scaling A B C hB
  · exact Block9W17.scaling A B C hB
  · exact Block9W18.scaling A B C hB

theorem determinant_shape (A B C : ℝ) (hB : B ≠ 0) :
    sourceDet 9 A B C = B ^ totalOrder 9 * Root9.g.eval (A*C/B^2) :=
  sourceDet_from_factors 9 Root9.gInt factors orders heval horder overall_factor (by rfl) A B C hB

theorem original_matrix_entry (A B C : ℝ)
    (i j : Sigma fun w : Fin (2*9) => Fin (blockSize 9 (w.val+1))) :
    orderedSourceMatrix 9 A B C i j =
      Quadratic.entry (blockRow 9 (i.1.val+1) i.2) (blockCol 9 (j.1.val+1) j.2) A B C := by
  apply orderedSourceMatrix_entry 9 A B C _ i j
  intro w
  fin_cases w
  · exact Block9W1.cols_size.trans Block9W1.rows_size.symm
  · exact Block9W2.cols_size.trans Block9W2.rows_size.symm
  · exact Block9W3.cols_size.trans Block9W3.rows_size.symm
  · exact Block9W4.cols_size.trans Block9W4.rows_size.symm
  · exact Block9W5.cols_size.trans Block9W5.rows_size.symm
  · exact Block9W6.cols_size.trans Block9W6.rows_size.symm
  · exact Block9W7.cols_size.trans Block9W7.rows_size.symm
  · exact Block9W8.cols_size.trans Block9W8.rows_size.symm
  · exact Block9W9.cols_size.trans Block9W9.rows_size.symm
  · exact Block9W10.cols_size.trans Block9W10.rows_size.symm
  · exact Block9W11.cols_size.trans Block9W11.rows_size.symm
  · exact Block9W12.cols_size.trans Block9W12.rows_size.symm
  · exact Block9W13.cols_size.trans Block9W13.rows_size.symm
  · exact Block9W14.cols_size.trans Block9W14.rows_size.symm
  · exact Block9W15.cols_size.trans Block9W15.rows_size.symm
  · exact Block9W16.cols_size.trans Block9W16.rows_size.symm
  · exact Block9W17.cols_size.trans Block9W17.rows_size.symm
  · exact Block9W18.cols_size.trans Block9W18.rows_size.symm

#print axioms determinant_shape

end PaperI.FiniteSlopes.Actual9
