import PaperILean.FiniteSlopesBlock8W12Rows0

namespace PaperI.FiniteSlopes.Block8W12
open DetCertificate

private theorem nonzero_diagonal : same (diagProd diagonal) [] = false := by decide

private noncomputable def atom0 : Coeffs := [1]

private noncomputable def atom1 : Coeffs := [6]

private noncomputable def atom2 : Coeffs := [1, 6]

private noncomputable def atom3 : Coeffs := [6, 36]

private noncomputable def atom4 : Coeffs := [2]

private noncomputable def atom5 : Coeffs := [2, 12]

private noncomputable def atom6 : Coeffs := [24]

private noncomputable def atom7 : Coeffs := [2, 0, 3]

private noncomputable def atom8 : Coeffs := [48, 288, 72, 432]

private noncomputable def atom9 : Coeffs := [120]

private noncomputable def atom10 : Coeffs := [1, 3]

private noncomputable def atom11 : Coeffs := [4, 5, 6]

private noncomputable def atom12 : Coeffs := [960, 9840, 30960, 49320, 70200, 51840, 38880]

private noncomputable def atom13 : Coeffs := [30]

private noncomputable def atom14 : Coeffs := [38, -398, -1341, -3020, -5380, 25320, 27900, 18000]

private noncomputable def atom15 : Coeffs := [9120, -2040, -1006800, -6635640, -23340180, -53559750, -38217870, 128346480, 425828880, 828613800, 987438600, 923594400, 504468000, 174960000]

private noncomputable def atom16 : Coeffs := [19, 935, 96, 6982, 31640, 37440, 320800, -54400, 210000, -1110000, -3816000, 3780000]

private noncomputable def atom17 : Coeffs := [138624, 6790752, -16128864, -803164128, -5176100880, -24184236312, -102704828112, -360155839752, -1245924242640, -3594883249968, -7083597570048, -7617957635232, 17586845753280, 103237512431040, 251167395421440, 398334526243200, 171039226924800, -532719548064000, -1387257777792000, -1940620006080000, -1251739889280000, -252108961920000, 1097545075200000, 991393344000000, 529079040000000]

private noncomputable def atom18 : Coeffs := [4]

private noncomputable def atom19 : Coeffs := [4, 24]

private noncomputable def atom20 : Coeffs := [8, 48, 12, 72]

private noncomputable def atom21 : Coeffs := [48, 492, 1548, 2466, 3510, 2592, 1944]

private noncomputable def atom22 : Coeffs := [7296, -1632, -805440, -5308512, -18672144, -42847800, -30574296, 102677184, 340663104, 662891040, 789950880, 738875520, 403574400, 139968000]

private noncomputable def atom23 : Coeffs := [-10]

private noncomputable def atom24 : Coeffs := [-10, -60]

private noncomputable def atom25 : Coeffs := [12]

private noncomputable def atom26 : Coeffs := [-5]

private noncomputable def atom27 : Coeffs := [-10, 0, -15]

private noncomputable def atom28 : Coeffs := [-3]

private noncomputable def atom29 : Coeffs := [-12, -51, -63, -54]

private noncomputable def atom30 : Coeffs := [-1]

private noncomputable def atom31 : Coeffs := [-38, 398, 1341, 3020, 5380, -25320, -27900, -18000]

private noncomputable def atom32 : Coeffs := [-19, -935, -96, -6982, -31640, -37440, -320800, 54400, -210000, 1110000, 3816000, -3780000]

private noncomputable def atom33 : Coeffs := [1, 20, 30]

private noncomputable def atom34 : Coeffs := [-1, 3, -18, 18]

private noncomputable def atom35 : Coeffs := [1, 2, 15, -10, 10]

private noncomputable def atom36 : Coeffs := [1, -6, 15, 70, -300, 300, 100]

private noncomputable def atom37 : Coeffs := [-1, -16, 23, -420, -909, -3384, -26943, 21900, -207690, 194560, 2610400, -6113600, -3306000, 11520000, -8226000, 3240000, 1620000]

private noncomputable def atom38 : Coeffs := [-128]

private noncomputable def atom39 : Coeffs := [128, 2048, -2944, 53760, 116352, 433152, 3448704, -2803200, 26584320, -24903680, -334131200, 782540800, 423168000, -1474560000, 1052928000, -414720000, -207360000]

private theorem factors_atom3 :
    decode atom3 = decode (prod [atom1, atom2]) :=
  same_sound (show same atom3 (prod [atom1, atom2]) = true from rfl)

private theorem factors_atom5 :
    decode atom5 = decode (prod [atom4, atom2]) :=
  same_sound (show same atom5 (prod [atom4, atom2]) = true from rfl)

private theorem factors_atom8 :
    decode atom8 = decode (prod [atom6, atom2, atom7]) :=
  same_sound (show same atom8 (prod [atom6, atom2, atom7]) = true from rfl)

private theorem factors_atom12 :
    decode atom12 = decode (prod [atom9, atom10, atom2, atom7, atom11]) :=
  same_sound (show same atom12 (prod [atom9, atom10, atom2, atom7, atom11]) = true from rfl)

private theorem factors_atom15 :
    decode atom15 = decode (prod [atom13, atom10, atom2, atom7, atom11, atom14]) :=
  same_sound (show same atom15 (prod [atom13, atom10, atom2, atom7, atom11, atom14]) = true from rfl)

private theorem factors_atom17 :
    decode atom17 = decode (prod [atom6, atom10, atom2, atom7, atom11, atom14, atom16]) :=
  same_sound (show same atom17 (prod [atom6, atom10, atom2, atom7, atom11, atom14, atom16]) = true from rfl)

private theorem factors_atom19 :
    decode atom19 = decode (prod [atom18, atom2]) :=
  same_sound (show same atom19 (prod [atom18, atom2]) = true from rfl)

private theorem factors_atom20 :
    decode atom20 = decode (prod [atom18, atom2, atom7]) :=
  same_sound (show same atom20 (prod [atom18, atom2, atom7]) = true from rfl)

private theorem factors_atom21 :
    decode atom21 = decode (prod [atom1, atom10, atom2, atom7, atom11]) :=
  same_sound (show same atom21 (prod [atom1, atom10, atom2, atom7, atom11]) = true from rfl)

private theorem factors_atom22 :
    decode atom22 = decode (prod [atom6, atom10, atom2, atom7, atom11, atom14]) :=
  same_sound (show same atom22 (prod [atom6, atom10, atom2, atom7, atom11, atom14]) = true from rfl)

private theorem factors_atom24 :
    decode atom24 = decode (prod [atom23, atom2]) :=
  same_sound (show same atom24 (prod [atom23, atom2]) = true from rfl)

private theorem factors_atom27 :
    decode atom27 = decode (prod [atom26, atom7]) :=
  same_sound (show same atom27 (prod [atom26, atom7]) = true from rfl)

private theorem factors_atom29 :
    decode atom29 = decode (prod [atom28, atom10, atom11]) :=
  same_sound (show same atom29 (prod [atom28, atom10, atom11]) = true from rfl)

private theorem factors_atom31 :
    decode atom31 = decode (prod [atom30, atom14]) :=
  same_sound (show same atom31 (prod [atom30, atom14]) = true from rfl)

private theorem factors_atom32 :
    decode atom32 = decode (prod [atom30, atom16]) :=
  same_sound (show same atom32 (prod [atom30, atom16]) = true from rfl)

private theorem factors_atom37 :
    decode atom37 = decode (prod [atom10, atom33, atom34, atom35, atom36]) :=
  same_sound (show same atom37 (prod [atom10, atom33, atom34, atom35, atom36]) = true from rfl)

private theorem factors_atom39 :
    decode atom39 = decode (prod [atom38, atom10, atom33, atom34, atom35, atom36]) :=
  same_sound (show same atom39 (prod [atom38, atom10, atom33, atom34, atom35, atom36]) = true from rfl)

private theorem diagonal_d :
    decode (diagProd diagonal) = decode (prod [atom0, atom0, atom1, atom1, atom2, atom4, atom2, atom6, atom2, atom7, atom9, atom10, atom2, atom7, atom11, atom13, atom10, atom2, atom7, atom11, atom14, atom6, atom10, atom2, atom7, atom11, atom14, atom16]) := by
  rw [decode_diagProd_eq_of_checked_factors _ [atom0, atom0, atom1, atom3, atom5, atom8, atom12, atom15, atom17] (by rfl)]
  simp only [prod_cons, factors_atom3, factors_atom5, factors_atom8, factors_atom12, factors_atom15, factors_atom17, prod_nil, mul_assoc, mul_one]

private theorem diagonal_l :
    decode (diagProd (fun i => sparseEntry (lower i) i)) = decode (prod [atom0, atom0, atom4, atom4, atom4, atom2, atom18, atom2, atom18, atom2, atom7, atom1, atom10, atom2, atom7, atom11, atom6, atom10, atom2, atom7, atom11, atom14]) := by
  rw [decode_diagProd_eq_of_checked_factors _ [atom0, atom0, atom4, atom4, atom5, atom19, atom20, atom21, atom22] (by rfl)]
  simp only [prod_cons, factors_atom5, factors_atom19, factors_atom20, factors_atom21, factors_atom22, prod_nil, mul_assoc, mul_one]

private theorem diagonal_u :
    decode (diagProd (fun i => upper i i)) = decode (prod [atom6, atom6, atom23, atom2, atom25, atom26, atom7, atom28, atom10, atom11, atom30, atom14, atom30, atom16, atom10, atom33, atom34, atom35, atom36]) := by
  rw [decode_diagProd_eq_of_checked_factors _ [atom6, atom6, atom24, atom25, atom27, atom29, atom31, atom32, atom37] (by rfl)]
  simp only [prod_cons, factors_atom24, factors_atom27, factors_atom29, factors_atom31, factors_atom32, factors_atom37, prod_nil, mul_assoc, mul_one]

private theorem signedFactor_correct :
    decode atom39 = Polynomial.C (swapSign r * swapSign c) * decode factor := by
  rw [← decode_scale]
  exact same_sound (by rfl)

private theorem products : decode (diagProd diagonal) * Polynomial.C (swapSign r * swapSign c) *
      decode factor = decode (diagProd (fun i => sparseEntry (lower i) i)) *
        decode (diagProd (fun i => upper i i)) := by
  rw [mul_assoc, ← signedFactor_correct, diagonal_d, diagonal_l, diagonal_u, factors_atom39]
  rw [← prod_decode_append, ← prod_decode_append]
  have left_decomp :
      ([atom0, atom0, atom1, atom1, atom2, atom4, atom2, atom6, atom2, atom7, atom9, atom10, atom2, atom7, atom11, atom13, atom10, atom2, atom7, atom11, atom14, atom6, atom10, atom2, atom7, atom11, atom14, atom16, atom38, atom10, atom33, atom34, atom35, atom36] : List Coeffs).Perm
        (([1, 1, 6, 6, 2, 24, 120, 30, 24, -128] : List ℤ).map (fun v => [v]) ++ [atom10, atom10, atom10, atom10, atom11, atom11, atom11, atom14, atom14, atom16, atom2, atom2, atom2, atom2, atom2, atom2, atom33, atom34, atom35, atom36, atom7, atom7, atom7, atom7]) := by decide
  have right_decomp :
      ([atom0, atom0, atom4, atom4, atom4, atom2, atom18, atom2, atom18, atom2, atom7, atom1, atom10, atom2, atom7, atom11, atom6, atom10, atom2, atom7, atom11, atom14, atom6, atom6, atom23, atom2, atom25, atom26, atom7, atom28, atom10, atom11, atom30, atom14, atom30, atom16, atom10, atom33, atom34, atom35, atom36] : List Coeffs).Perm
        (([1, 1, 2, 2, 2, 4, 4, 6, 24, 24, 24, -10, 12, -5, -3, -1, -1] : List ℤ).map (fun v => [v]) ++ [atom10, atom10, atom10, atom10, atom11, atom11, atom11, atom14, atom14, atom16, atom2, atom2, atom2, atom2, atom2, atom2, atom33, atom34, atom35, atom36, atom7, atom7, atom7, atom7]) := by decide
  change decode (prod [atom0, atom0, atom1, atom1, atom2, atom4, atom2, atom6, atom2, atom7, atom9, atom10, atom2, atom7, atom11, atom13, atom10, atom2, atom7, atom11, atom14, atom6, atom10, atom2, atom7, atom11, atom14, atom16, atom38, atom10, atom33, atom34, atom35, atom36]) = decode (prod [atom0, atom0, atom4, atom4, atom4, atom2, atom18, atom2, atom18, atom2, atom7, atom1, atom10, atom2, atom7, atom11, atom6, atom10, atom2, atom7, atom11, atom14, atom6, atom6, atom23, atom2, atom25, atom26, atom7, atom28, atom10, atom11, atom30, atom14, atom30, atom16, atom10, atom33, atom34, atom35, atom36])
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

theorem determinant : (matrix input).det = decode factor :=
  det_of_scaled_LU_algebraic input upper lower factor diagonal r c
    nonzero_diagonal is_lower is_upper (fun i j => entries i j) products

#print axioms determinant

end PaperI.FiniteSlopes.Block8W12
