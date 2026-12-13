import PaperILean.FiniteSlopesBlock8W13Rows0

namespace PaperI.FiniteSlopes.Block8W13
open DetCertificate

private theorem nonzero_diagonal : same (diagProd diagonal) [] = false := by decide

private noncomputable def atom0 : Coeffs := [1]

private noncomputable def atom1 : Coeffs := [12]

private noncomputable def atom2 : Coeffs := [30]

private noncomputable def atom3 : Coeffs := [1, 5]

private noncomputable def atom4 : Coeffs := [30, 150]

private noncomputable def atom5 : Coeffs := [1, 4, 1]

private noncomputable def atom6 : Coeffs := [7, 20, 30]

private noncomputable def atom7 : Coeffs := [7, 83, 357, 725, 730, 150]

private noncomputable def atom8 : Coeffs := [180]

private noncomputable def atom9 : Coeffs := [1, 10, 31, 0, 8, 160, 60]

private noncomputable def atom10 : Coeffs := [1260, 27540, 252720, 1236240, 3438540, 5707620, 7323480, 13059000, 25786800, 29070000, 12204000, 1620000]

private noncomputable def atom11 : Coeffs := [60]

private noncomputable def atom12 : Coeffs := [11, 103, 432, 245, 8350, 21930, -18400, -24500, -33000, 9000]

private noncomputable def atom13 : Coeffs := [4620, 144240, 2053620, 17278260, 97200000, 423505440, 1715917140, 6511083060, 18882345420, 34547141400, 34046018400, 20670508800, 45776802000, 78271128000, -81641160000, -416846520000, -544891800000, -352011600000, -60264000000, 18792000000, 4860000000]

private noncomputable def atom14 : Coeffs := [2]

private noncomputable def atom15 : Coeffs := [3]

private noncomputable def atom16 : Coeffs := [14, 166, 714, 1450, 1460, 300]

private noncomputable def atom17 : Coeffs := [210, 4590, 42120, 206040, 573090, 951270, 1220580, 2176500, 4297800, 4845000, 2034000, 270000]

private noncomputable def atom18 : Coeffs := [10]

private noncomputable def atom19 : Coeffs := [10, 50]

private noncomputable def atom20 : Coeffs := [-30]

private noncomputable def atom21 : Coeffs := [-210, -1440, -3510, -4200, -900]

private noncomputable def atom22 : Coeffs := [-30, -300, -930, 0, -240, -4800, -1800]

private noncomputable def atom23 : Coeffs := [-2]

private noncomputable def atom24 : Coeffs := [-22, -206, -864, -490, -16700, -43860, 36800, 49000, 66000, -18000]

private noncomputable def atom25 : Coeffs := [-1]

private noncomputable def atom26 : Coeffs := [1, 8, 60, 0, 36]

private noncomputable def atom27 : Coeffs := [1, 5, 45, 300, 1950, -3825, 10125, 0, 0, -17500, 2500]

private noncomputable def atom28 : Coeffs := [-1, -13, -145, -960, -7086, -29955, -98145, 137700, -677700, 155200, -227000, 1030000, -150000, 630000, -90000]

private noncomputable def atom29 : Coeffs := [100]

private noncomputable def atom30 : Coeffs := [100, 1300, 14500, 96000, 708600, 2995500, 9814500, -13770000, 67770000, -15520000, 22700000, -103000000, 15000000, -63000000, 9000000]

private theorem factors_atom4 :
    decode atom4 = decode (prod [atom2, atom3]) :=
  same_sound (show same atom4 (prod [atom2, atom3]) = true from rfl)

private theorem factors_atom7 :
    decode atom7 = decode (prod [atom3, atom5, atom6]) :=
  same_sound (show same atom7 (prod [atom3, atom5, atom6]) = true from rfl)

private theorem factors_atom10 :
    decode atom10 = decode (prod [atom8, atom3, atom5, atom6, atom9]) :=
  same_sound (show same atom10 (prod [atom8, atom3, atom5, atom6, atom9]) = true from rfl)

private theorem factors_atom13 :
    decode atom13 = decode (prod [atom11, atom3, atom5, atom6, atom9, atom12]) :=
  same_sound (show same atom13 (prod [atom11, atom3, atom5, atom6, atom9, atom12]) = true from rfl)

private theorem factors_atom16 :
    decode atom16 = decode (prod [atom14, atom3, atom5, atom6]) :=
  same_sound (show same atom16 (prod [atom14, atom3, atom5, atom6]) = true from rfl)

private theorem factors_atom17 :
    decode atom17 = decode (prod [atom2, atom3, atom5, atom6, atom9]) :=
  same_sound (show same atom17 (prod [atom2, atom3, atom5, atom6, atom9]) = true from rfl)

private theorem factors_atom19 :
    decode atom19 = decode (prod [atom18, atom3]) :=
  same_sound (show same atom19 (prod [atom18, atom3]) = true from rfl)

private theorem factors_atom21 :
    decode atom21 = decode (prod [atom20, atom5, atom6]) :=
  same_sound (show same atom21 (prod [atom20, atom5, atom6]) = true from rfl)

private theorem factors_atom22 :
    decode atom22 = decode (prod [atom20, atom9]) :=
  same_sound (show same atom22 (prod [atom20, atom9]) = true from rfl)

private theorem factors_atom24 :
    decode atom24 = decode (prod [atom23, atom12]) :=
  same_sound (show same atom24 (prod [atom23, atom12]) = true from rfl)

private theorem factors_atom28 :
    decode atom28 = decode (prod [atom25, atom26, atom27]) :=
  same_sound (show same atom28 (prod [atom25, atom26, atom27]) = true from rfl)

private theorem factors_atom30 :
    decode atom30 = decode (prod [atom29, atom26, atom27]) :=
  same_sound (show same atom30 (prod [atom29, atom26, atom27]) = true from rfl)

private theorem diagonal_d :
    decode (diagProd diagonal) = decode (prod [atom0, atom1, atom2, atom3, atom3, atom5, atom6, atom8, atom3, atom5, atom6, atom9, atom11, atom3, atom5, atom6, atom9, atom12]) := by
  rw [decode_diagProd_eq_of_checked_factors _ [atom0, atom1, atom4, atom7, atom10, atom13] (by rfl)]
  simp only [prod_cons, factors_atom4, factors_atom7, factors_atom10, factors_atom13, prod_nil, mul_assoc, mul_one]

private theorem diagonal_l :
    decode (diagProd (fun i => sparseEntry (lower i) i)) = decode (prod [atom0, atom14, atom15, atom3, atom14, atom3, atom5, atom6, atom2, atom3, atom5, atom6, atom9]) := by
  rw [decode_diagProd_eq_of_checked_factors _ [atom0, atom14, atom15, atom3, atom16, atom17] (by rfl)]
  simp only [prod_cons, factors_atom16, factors_atom17, prod_nil, mul_assoc, mul_one]

private theorem diagonal_u :
    decode (diagProd (fun i => upper i i)) = decode (prod [atom11, atom18, atom3, atom20, atom5, atom6, atom20, atom9, atom23, atom12, atom25, atom26, atom27]) := by
  rw [decode_diagProd_eq_of_checked_factors _ [atom11, atom19, atom21, atom22, atom24, atom28] (by rfl)]
  simp only [prod_cons, factors_atom19, factors_atom21, factors_atom22, factors_atom24, factors_atom28, prod_nil, mul_assoc, mul_one]

private theorem signedFactor_correct :
    decode atom30 = Polynomial.C (swapSign r * swapSign c) * decode factor := by
  rw [← decode_scale]
  exact same_sound (by rfl)

private theorem products : decode (diagProd diagonal) * Polynomial.C (swapSign r * swapSign c) *
      decode factor = decode (diagProd (fun i => sparseEntry (lower i) i)) *
        decode (diagProd (fun i => upper i i)) := by
  rw [mul_assoc, ← signedFactor_correct, diagonal_d, diagonal_l, diagonal_u, factors_atom30]
  rw [← prod_decode_append, ← prod_decode_append]
  have left_decomp :
      ([atom0, atom1, atom2, atom3, atom3, atom5, atom6, atom8, atom3, atom5, atom6, atom9, atom11, atom3, atom5, atom6, atom9, atom12, atom29, atom26, atom27] : List Coeffs).Perm
        (([1, 12, 30, 180, 60, 100] : List ℤ).map (fun v => [v]) ++ [atom12, atom26, atom27, atom3, atom3, atom3, atom3, atom5, atom5, atom5, atom6, atom6, atom6, atom9, atom9]) := by decide
  have right_decomp :
      ([atom0, atom14, atom15, atom3, atom14, atom3, atom5, atom6, atom2, atom3, atom5, atom6, atom9, atom11, atom18, atom3, atom20, atom5, atom6, atom20, atom9, atom23, atom12, atom25, atom26, atom27] : List Coeffs).Perm
        (([1, 2, 3, 2, 30, 60, 10, -30, -30, -2, -1] : List ℤ).map (fun v => [v]) ++ [atom12, atom26, atom27, atom3, atom3, atom3, atom3, atom5, atom5, atom5, atom6, atom6, atom6, atom9, atom9]) := by decide
  change decode (prod [atom0, atom1, atom2, atom3, atom3, atom5, atom6, atom8, atom3, atom5, atom6, atom9, atom11, atom3, atom5, atom6, atom9, atom12, atom29, atom26, atom27]) = decode (prod [atom0, atom14, atom15, atom3, atom14, atom3, atom5, atom6, atom2, atom3, atom5, atom6, atom9, atom11, atom18, atom3, atom20, atom5, atom6, atom20, atom9, atom23, atom12, atom25, atom26, atom27])
  rw [prod_decode_congr_perm left_decomp, prod_decode_congr_perm right_decomp,
    prod_decode_append, prod_decode_append, prod_constants, prod_constants]
  rfl

private theorem is_lower (i j : Fin n) (h : i < j) : same (sparseEntry (lower i) j) [] = true := by
  have test : ∀ i j : Fin n, i < j → same (sparseEntry (lower i) j) [] = true := by decide
  exact test i j h

private theorem is_upper (i j : Fin n) (h : j < i) : same (upper i j) [] = true := by
  have test : ∀ i j : Fin n, j < i → same (upper i j) [] = true := by decide
  exact test i j h

private theorem entries (i : Fin n) : ∀ j, entryCheck i j = true := by
  fin_cases i
  · exact row_0
  · exact row_1
  · exact row_2
  · exact row_3
  · exact row_4
  · exact row_5

theorem determinant : (matrix input).det = decode factor :=
  det_of_scaled_LU_algebraic input upper lower factor diagonal r c
    nonzero_diagonal is_lower is_upper (fun i j => entries i j) products

#print axioms determinant

end PaperI.FiniteSlopes.Block8W13
