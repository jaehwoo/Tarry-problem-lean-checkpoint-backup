import PaperILean.FiniteSlopesBlock8W10Rows0

namespace PaperI.FiniteSlopes.Block8W10
open DetCertificate

private theorem nonzero_diagonal : same (diagProd diagonal) [] = false := by decide

private noncomputable def atom0 : Coeffs := [1]

private noncomputable def atom1 : Coeffs := [2]

private noncomputable def atom2 : Coeffs := [6]

private noncomputable def atom3 : Coeffs := [24]

private noncomputable def atom4 : Coeffs := [-1, 5]

private noncomputable def atom5 : Coeffs := [-24, 120]

private noncomputable def atom6 : Coeffs := [12]

private noncomputable def atom7 : Coeffs := [-7, 25, 0, 6]

private noncomputable def atom8 : Coeffs := [84, -720, 1500, -72, 360]

private noncomputable def atom9 : Coeffs := [36]

private noncomputable def atom10 : Coeffs := [10, -63, 81, -72, 72]

private noncomputable def atom11 : Coeffs := [2520, -37476, 201492, -478764, 562572, -565056, 427032, -93312, 77760]

private noncomputable def atom12 : Coeffs := [72]

private noncomputable def atom13 : Coeffs := [-121, 499, -1098, 1710, -1836, 720]

private noncomputable def atom14 : Coeffs := [-609840, 11584152, -91696032, 407865600, -1193846688, 2579899464, -4333892688, 5661788544, -5737381632, 4627956384, -2871630144, 1223506944, -419904000, 111974400]

private noncomputable def atom15 : Coeffs := [-1, -34, 935, -4406, 5680, 11104, -43584, 52680, -26856, 4320]

private noncomputable def atom16 : Coeffs := [304920, 4575204, -436182768, 8113968324, -76456519272, 441202130460, -1681154473680, 4287729442860, -6617494423440, 1528001025984, 24798764086272, -86473039022352, 182892325850208, -286563301807392, 352574014382784, -348853896776448, 279103662652032, -178851643678080, 90556038104832, -36132389839872, 11230651607040, -2410584883200, 241864704000]

private noncomputable def atom17 : Coeffs := [-2, 10]

private noncomputable def atom18 : Coeffs := [3]

private noncomputable def atom19 : Coeffs := [21, -180, 375, -18, 90]

private noncomputable def atom20 : Coeffs := [840, -12492, 67164, -159588, 187524, -188352, 142344, -31104, 25920]

private noncomputable def atom21 : Coeffs := [18]

private noncomputable def atom22 : Coeffs := [-152460, 2896038, -22924008, 101966400, -298461672, 644974866, -1083473172, 1415447136, -1434345408, 1156989096, -717907536, 305876736, -104976000, 27993600]

private noncomputable def atom23 : Coeffs := [-6]

private noncomputable def atom24 : Coeffs := [-3]

private noncomputable def atom25 : Coeffs := [21, -75, 0, -18]

private noncomputable def atom26 : Coeffs := [4]

private noncomputable def atom27 : Coeffs := [40, -252, 324, -288, 288]

private noncomputable def atom28 : Coeffs := [-242, 998, -2196, 3420, -3672, 1440]

private noncomputable def atom29 : Coeffs := [-2]

private noncomputable def atom30 : Coeffs := [2, 68, -1870, 8812, -11360, -22208, 87168, -105360, 53712, -8640]

private noncomputable def atom31 : Coeffs := [-1, 1]

private noncomputable def atom32 : Coeffs := [1, 2]

private noncomputable def atom33 : Coeffs := [-1, 3]

private noncomputable def atom34 : Coeffs := [1, 3]

private noncomputable def atom35 : Coeffs := [1, -3, 3, 2]

private noncomputable def atom36 : Coeffs := [-1, 3, -18, 18]

private noncomputable def atom37 : Coeffs := [1, -7, 15, -10, 10]

private noncomputable def atom38 : Coeffs := [-1, 12, -63, 168, 36, -2160, 7425, -8352, -10665, 44428, -57792, 41184, -14220, -6480, 6480]

private noncomputable def atom39 : Coeffs := [-768]

private noncomputable def atom40 : Coeffs := [768, -9216, 48384, -129024, -27648, 1658880, -5702400, 6414336, 8190720, -34120704, 44384256, -31629312, 10920960, 4976640, -4976640]

private theorem factors_atom5 :
    decode atom5 = decode (prod [atom3, atom4]) :=
  same_sound (show same atom5 (prod [atom3, atom4]) = true from rfl)

private theorem factors_atom8 :
    decode atom8 = decode (prod [atom6, atom4, atom7]) :=
  same_sound (show same atom8 (prod [atom6, atom4, atom7]) = true from rfl)

private theorem factors_atom11 :
    decode atom11 = decode (prod [atom9, atom4, atom7, atom10]) :=
  same_sound (show same atom11 (prod [atom9, atom4, atom7, atom10]) = true from rfl)

private theorem factors_atom14 :
    decode atom14 = decode (prod [atom12, atom4, atom7, atom10, atom13]) :=
  same_sound (show same atom14 (prod [atom12, atom4, atom7, atom10, atom13]) = true from rfl)

private theorem factors_atom16 :
    decode atom16 = decode (prod [atom9, atom4, atom7, atom10, atom13, atom15]) :=
  same_sound (show same atom16 (prod [atom9, atom4, atom7, atom10, atom13, atom15]) = true from rfl)

private theorem factors_atom17 :
    decode atom17 = decode (prod [atom1, atom4]) :=
  same_sound (show same atom17 (prod [atom1, atom4]) = true from rfl)

private theorem factors_atom19 :
    decode atom19 = decode (prod [atom18, atom4, atom7]) :=
  same_sound (show same atom19 (prod [atom18, atom4, atom7]) = true from rfl)

private theorem factors_atom20 :
    decode atom20 = decode (prod [atom6, atom4, atom7, atom10]) :=
  same_sound (show same atom20 (prod [atom6, atom4, atom7, atom10]) = true from rfl)

private theorem factors_atom22 :
    decode atom22 = decode (prod [atom21, atom4, atom7, atom10, atom13]) :=
  same_sound (show same atom22 (prod [atom21, atom4, atom7, atom10, atom13]) = true from rfl)

private theorem factors_atom25 :
    decode atom25 = decode (prod [atom24, atom7]) :=
  same_sound (show same atom25 (prod [atom24, atom7]) = true from rfl)

private theorem factors_atom27 :
    decode atom27 = decode (prod [atom26, atom10]) :=
  same_sound (show same atom27 (prod [atom26, atom10]) = true from rfl)

private theorem factors_atom28 :
    decode atom28 = decode (prod [atom1, atom13]) :=
  same_sound (show same atom28 (prod [atom1, atom13]) = true from rfl)

private theorem factors_atom30 :
    decode atom30 = decode (prod [atom29, atom15]) :=
  same_sound (show same atom30 (prod [atom29, atom15]) = true from rfl)

private theorem factors_atom38 :
    decode atom38 = decode (prod [atom31, atom32, atom33, atom34, atom35, atom36, atom37]) :=
  same_sound (show same atom38 (prod [atom31, atom32, atom33, atom34, atom35, atom36, atom37]) = true from rfl)

private theorem factors_atom40 :
    decode atom40 = decode (prod [atom39, atom31, atom32, atom33, atom34, atom35, atom36, atom37]) :=
  same_sound (show same atom40 (prod [atom39, atom31, atom32, atom33, atom34, atom35, atom36, atom37]) = true from rfl)

private theorem diagonal_d :
    decode (diagProd diagonal) = decode (prod [atom0, atom0, atom0, atom0, atom0, atom0, atom0, atom1, atom2, atom1, atom1, atom3, atom4, atom6, atom4, atom7, atom9, atom4, atom7, atom10, atom12, atom4, atom7, atom10, atom13, atom9, atom4, atom7, atom10, atom13, atom15]) := by
  rw [decode_diagProd_eq_of_checked_factors _ [atom0, atom0, atom0, atom0, atom0, atom0, atom0, atom1, atom2, atom1, atom1, atom5, atom8, atom11, atom14, atom16] (by rfl)]
  simp only [prod_cons, factors_atom5, factors_atom8, factors_atom11, factors_atom14, factors_atom16, prod_nil, mul_assoc, mul_one]

private theorem diagonal_l :
    decode (diagProd (fun i => sparseEntry (lower i) i)) = decode (prod [atom0, atom0, atom0, atom0, atom0, atom0, atom0, atom1, atom1, atom1, atom0, atom2, atom1, atom4, atom18, atom4, atom7, atom6, atom4, atom7, atom10, atom21, atom4, atom7, atom10, atom13]) := by
  rw [decode_diagProd_eq_of_checked_factors _ [atom0, atom0, atom0, atom0, atom0, atom0, atom0, atom1, atom1, atom1, atom0, atom2, atom17, atom19, atom20, atom22] (by rfl)]
  simp only [prod_cons, factors_atom17, factors_atom19, factors_atom20, factors_atom22, prod_nil, mul_assoc, mul_one]

private theorem diagonal_u :
    decode (diagProd (fun i => upper i i)) = decode (prod [atom1, atom1, atom1, atom2, atom1, atom3, atom2, atom0, atom23, atom1, atom1, atom4, atom24, atom7, atom26, atom10, atom1, atom13, atom29, atom15, atom31, atom32, atom33, atom34, atom35, atom36, atom37]) := by
  rw [decode_diagProd_eq_of_checked_factors _ [atom1, atom1, atom1, atom2, atom1, atom3, atom2, atom0, atom23, atom1, atom17, atom25, atom27, atom28, atom30, atom38] (by rfl)]
  simp only [prod_cons, factors_atom17, factors_atom25, factors_atom27, factors_atom28, factors_atom30, factors_atom38, prod_nil, mul_assoc, mul_one]

private theorem signedFactor_correct :
    decode atom40 = Polynomial.C (swapSign r * swapSign c) * decode factor := by
  rw [← decode_scale]
  exact same_sound (by rfl)

private theorem products : decode (diagProd diagonal) * Polynomial.C (swapSign r * swapSign c) *
      decode factor = decode (diagProd (fun i => sparseEntry (lower i) i)) *
        decode (diagProd (fun i => upper i i)) := by
  rw [mul_assoc, ← signedFactor_correct, diagonal_d, diagonal_l, diagonal_u, factors_atom40]
  rw [← prod_decode_append, ← prod_decode_append]
  have left_decomp :
      ([atom0, atom0, atom0, atom0, atom0, atom0, atom0, atom1, atom2, atom1, atom1, atom3, atom4, atom6, atom4, atom7, atom9, atom4, atom7, atom10, atom12, atom4, atom7, atom10, atom13, atom9, atom4, atom7, atom10, atom13, atom15, atom39, atom31, atom32, atom33, atom34, atom35, atom36, atom37] : List Coeffs).Perm
        (([1, 1, 1, 1, 1, 1, 1, 2, 6, 2, 2, 24, 12, 36, 72, 36, -768] : List ℤ).map (fun v => [v]) ++ [atom10, atom10, atom10, atom13, atom13, atom15, atom31, atom32, atom33, atom34, atom35, atom36, atom37, atom4, atom4, atom4, atom4, atom4, atom7, atom7, atom7, atom7]) := by decide
  have right_decomp :
      ([atom0, atom0, atom0, atom0, atom0, atom0, atom0, atom1, atom1, atom1, atom0, atom2, atom1, atom4, atom18, atom4, atom7, atom6, atom4, atom7, atom10, atom21, atom4, atom7, atom10, atom13, atom1, atom1, atom1, atom2, atom1, atom3, atom2, atom0, atom23, atom1, atom1, atom4, atom24, atom7, atom26, atom10, atom1, atom13, atom29, atom15, atom31, atom32, atom33, atom34, atom35, atom36, atom37] : List Coeffs).Perm
        (([1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 1, 6, 2, 3, 12, 18, 2, 2, 2, 6, 2, 24, 6, 1, -6, 2, 2, -3, 4, 2, -2] : List ℤ).map (fun v => [v]) ++ [atom10, atom10, atom10, atom13, atom13, atom15, atom31, atom32, atom33, atom34, atom35, atom36, atom37, atom4, atom4, atom4, atom4, atom4, atom7, atom7, atom7, atom7]) := by decide
  change decode (prod [atom0, atom0, atom0, atom0, atom0, atom0, atom0, atom1, atom2, atom1, atom1, atom3, atom4, atom6, atom4, atom7, atom9, atom4, atom7, atom10, atom12, atom4, atom7, atom10, atom13, atom9, atom4, atom7, atom10, atom13, atom15, atom39, atom31, atom32, atom33, atom34, atom35, atom36, atom37]) = decode (prod [atom0, atom0, atom0, atom0, atom0, atom0, atom0, atom1, atom1, atom1, atom0, atom2, atom1, atom4, atom18, atom4, atom7, atom6, atom4, atom7, atom10, atom21, atom4, atom7, atom10, atom13, atom1, atom1, atom1, atom2, atom1, atom3, atom2, atom0, atom23, atom1, atom1, atom4, atom24, atom7, atom26, atom10, atom1, atom13, atom29, atom15, atom31, atom32, atom33, atom34, atom35, atom36, atom37])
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
  · exact row_6
  · exact row_7
  · exact row_8
  · exact row_9
  · exact row_10
  · exact row_11
  · exact row_12
  · exact row_13
  · exact row_14
  · exact row_15

theorem determinant : (matrix input).det = decode factor :=
  det_of_scaled_LU_algebraic input upper lower factor diagonal r c
    nonzero_diagonal is_lower is_upper (fun i j => entries i j) products

#print axioms determinant

end PaperI.FiniteSlopes.Block8W10
