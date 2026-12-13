import PaperILean.FiniteSlopesBlock8W11Rows0

namespace PaperI.FiniteSlopes.Block8W11
open DetCertificate

private theorem nonzero_diagonal : same (diagProd diagonal) [] = false := by decide

private noncomputable def atom0 : Coeffs := [1]

private noncomputable def atom1 : Coeffs := [6]

private noncomputable def atom2 : Coeffs := [12]

private noncomputable def atom3 : Coeffs := [7, 4]

private noncomputable def atom4 : Coeffs := [42, 24]

private noncomputable def atom5 : Coeffs := [30]

private noncomputable def atom6 : Coeffs := [-5, 36]

private noncomputable def atom7 : Coeffs := [-1050, 6960, 4320]

private noncomputable def atom8 : Coeffs := [-2, -8, -35, 75]

private noncomputable def atom9 : Coeffs := [840, -2208, -11028, -142764, 148320, 129600]

private noncomputable def atom10 : Coeffs := [24]

private noncomputable def atom11 : Coeffs := [1, 3]

private noncomputable def atom12 : Coeffs := [5, -35, 57, -68, -10, 60]

private noncomputable def atom13 : Coeffs := [8400, -55680, -102600, -601512, 7438080, 7792200, -43942200, 77758752, -49319280, -97964640, 61171200, 46656000]

private noncomputable def atom14 : Coeffs := [-25, 140, -67, -779, 2128, -2540, 4140, 900]

private noncomputable def atom15 : Coeffs := [-105000, 1599000, -7693500, 22010880, -167052420, 914622192, -1685086632, -2772033732, 21253305996, -53923901520, 83990252136, -67761401280, 3974922960, 62273808000, -82592157600, -5249448000, 39035520000, 6998400000]

private noncomputable def atom16 : Coeffs := [-31, 331, -93, -4735, 15334, -33900, 23864, -20552, 91440, -254880, 79920, -97200, 64800]

private noncomputable def atom17 : Coeffs := [1627500, -42162000, 388766250, -1440208890, 1999193400, -10593681156, 45804020202, 436371847632, -4642115422896, 18743711356920, -35853321298236, -10864317510882, 282081875547672, -921030503404572, 1810274011109856, -2697484139417736, 3798028577410272, -6232565185667856, 10708243451518080, -15110140364772000, 14229085148300160, -6018126671707200, -5137869071808000, 10067726417616000, -3816324113472000, 1167162475680000, -1752879450240000, -1787552323200000, 924628608000000, 226748160000000]

private noncomputable def atom18 : Coeffs := [2]

private noncomputable def atom19 : Coeffs := [3]

private noncomputable def atom20 : Coeffs := [21, 12]

private noncomputable def atom21 : Coeffs := [-35, 232, 144]

private noncomputable def atom22 : Coeffs := [140, -368, -1838, -23794, 24720, 21600]

private noncomputable def atom23 : Coeffs := [700, -6740, 11670, -85136, 875248, -1976394, 2267332, -322100, -3143640, 1267200, 1296000]

private noncomputable def atom24 : Coeffs := [-52500, 799500, -3846750, 11005440, -83526210, 457311096, -842543316, -1386016866, 10626652998, -26961950760, 41995126068, -33880700640, 1987461480, 31136904000, -41296078800, -2624724000, 19517760000, 3499200000]

private noncomputable def atom25 : Coeffs := [-12]

private noncomputable def atom26 : Coeffs := [-84, -48]

private noncomputable def atom27 : Coeffs := [-10]

private noncomputable def atom28 : Coeffs := [50, -360]

private noncomputable def atom29 : Coeffs := [-24]

private noncomputable def atom30 : Coeffs := [48, 192, 840, -1800]

private noncomputable def atom31 : Coeffs := [-6]

private noncomputable def atom32 : Coeffs := [-30, 120, 288, -618, 1284, -180, -1080]

private noncomputable def atom33 : Coeffs := [-1]

private noncomputable def atom34 : Coeffs := [25, -140, 67, 779, -2128, 2540, -4140, -900]

private noncomputable def atom35 : Coeffs := [31, -331, 93, 4735, -15334, 33900, -23864, 20552, -91440, 254880, -79920, 97200, -64800]

private noncomputable def atom36 : Coeffs := [1, -4, 6, 0, 9]

private noncomputable def atom37 : Coeffs := [1, 8, 60, 0, 36]

private noncomputable def atom38 : Coeffs := [-1, 9, -36, 75, -99, 45, -120, 900, -900, 100]

private noncomputable def atom39 : Coeffs := [1, -5, 34, -429, 3156, -12828, 33690, -60729, 83055, -135109, 341348, -607660, 571296, -800280, 726480, -367200, 291600, -32400]

private noncomputable def atom40 : Coeffs := [-144]

private noncomputable def atom41 : Coeffs := [144, -720, 4896, -61776, 454464, -1847232, 4851360, -8744976, 11959920, -19455696, 49154112, -87503040, 82266624, -115240320, 104613120, -52876800, 41990400, -4665600]

private theorem factors_atom4 :
    decode atom4 = decode (prod [atom1, atom3]) :=
  same_sound (show same atom4 (prod [atom1, atom3]) = true from rfl)

private theorem factors_atom7 :
    decode atom7 = decode (prod [atom5, atom3, atom6]) :=
  same_sound (show same atom7 (prod [atom5, atom3, atom6]) = true from rfl)

private theorem factors_atom9 :
    decode atom9 = decode (prod [atom2, atom3, atom6, atom8]) :=
  same_sound (show same atom9 (prod [atom2, atom3, atom6, atom8]) = true from rfl)

private theorem factors_atom13 :
    decode atom13 = decode (prod [atom10, atom11, atom3, atom6, atom8, atom12]) :=
  same_sound (show same atom13 (prod [atom10, atom11, atom3, atom6, atom8, atom12]) = true from rfl)

private theorem factors_atom15 :
    decode atom15 = decode (prod [atom2, atom3, atom6, atom8, atom12, atom14]) :=
  same_sound (show same atom15 (prod [atom2, atom3, atom6, atom8, atom12, atom14]) = true from rfl)

private theorem factors_atom17 :
    decode atom17 = decode (prod [atom1, atom3, atom6, atom8, atom12, atom14, atom16]) :=
  same_sound (show same atom17 (prod [atom1, atom3, atom6, atom8, atom12, atom14, atom16]) = true from rfl)

private theorem factors_atom20 :
    decode atom20 = decode (prod [atom19, atom3]) :=
  same_sound (show same atom20 (prod [atom19, atom3]) = true from rfl)

private theorem factors_atom21 :
    decode atom21 = decode (prod [atom3, atom6]) :=
  same_sound (show same atom21 (prod [atom3, atom6]) = true from rfl)

private theorem factors_atom22 :
    decode atom22 = decode (prod [atom18, atom3, atom6, atom8]) :=
  same_sound (show same atom22 (prod [atom18, atom3, atom6, atom8]) = true from rfl)

private theorem factors_atom23 :
    decode atom23 = decode (prod [atom18, atom3, atom6, atom8, atom12]) :=
  same_sound (show same atom23 (prod [atom18, atom3, atom6, atom8, atom12]) = true from rfl)

private theorem factors_atom24 :
    decode atom24 = decode (prod [atom1, atom3, atom6, atom8, atom12, atom14]) :=
  same_sound (show same atom24 (prod [atom1, atom3, atom6, atom8, atom12, atom14]) = true from rfl)

private theorem factors_atom26 :
    decode atom26 = decode (prod [atom25, atom3]) :=
  same_sound (show same atom26 (prod [atom25, atom3]) = true from rfl)

private theorem factors_atom28 :
    decode atom28 = decode (prod [atom27, atom6]) :=
  same_sound (show same atom28 (prod [atom27, atom6]) = true from rfl)

private theorem factors_atom30 :
    decode atom30 = decode (prod [atom29, atom8]) :=
  same_sound (show same atom30 (prod [atom29, atom8]) = true from rfl)

private theorem factors_atom32 :
    decode atom32 = decode (prod [atom31, atom11, atom12]) :=
  same_sound (show same atom32 (prod [atom31, atom11, atom12]) = true from rfl)

private theorem factors_atom34 :
    decode atom34 = decode (prod [atom33, atom14]) :=
  same_sound (show same atom34 (prod [atom33, atom14]) = true from rfl)

private theorem factors_atom35 :
    decode atom35 = decode (prod [atom33, atom16]) :=
  same_sound (show same atom35 (prod [atom33, atom16]) = true from rfl)

private theorem factors_atom39 :
    decode atom39 = decode (prod [atom33, atom36, atom37, atom38]) :=
  same_sound (show same atom39 (prod [atom33, atom36, atom37, atom38]) = true from rfl)

private theorem factors_atom41 :
    decode atom41 = decode (prod [atom40, atom36, atom37, atom38]) :=
  same_sound (show same atom41 (prod [atom40, atom36, atom37, atom38]) = true from rfl)

private theorem diagonal_d :
    decode (diagProd diagonal) = decode (prod [atom0, atom0, atom0, atom0, atom1, atom2, atom1, atom3, atom5, atom3, atom6, atom2, atom3, atom6, atom8, atom10, atom11, atom3, atom6, atom8, atom12, atom2, atom3, atom6, atom8, atom12, atom14, atom1, atom3, atom6, atom8, atom12, atom14, atom16]) := by
  rw [decode_diagProd_eq_of_checked_factors _ [atom0, atom0, atom0, atom0, atom1, atom2, atom4, atom7, atom9, atom13, atom15, atom17] (by rfl)]
  simp only [prod_cons, factors_atom4, factors_atom7, factors_atom9, factors_atom13, factors_atom15, factors_atom17, prod_nil, mul_assoc, mul_one]

private theorem diagonal_l :
    decode (diagProd (fun i => sparseEntry (lower i) i)) = decode (prod [atom0, atom0, atom0, atom0, atom18, atom0, atom0, atom19, atom3, atom3, atom6, atom18, atom3, atom6, atom8, atom18, atom3, atom6, atom8, atom12, atom1, atom3, atom6, atom8, atom12, atom14]) := by
  rw [decode_diagProd_eq_of_checked_factors _ [atom0, atom0, atom0, atom0, atom18, atom0, atom0, atom20, atom21, atom22, atom23, atom24] (by rfl)]
  simp only [prod_cons, factors_atom20, factors_atom21, factors_atom22, factors_atom23, factors_atom24, prod_nil, mul_assoc, mul_one]

private theorem diagonal_u :
    decode (diagProd (fun i => upper i i)) = decode (prod [atom1, atom1, atom1, atom2, atom1, atom25, atom3, atom27, atom6, atom29, atom8, atom31, atom11, atom12, atom33, atom14, atom33, atom16, atom33, atom36, atom37, atom38]) := by
  rw [decode_diagProd_eq_of_checked_factors _ [atom1, atom1, atom1, atom2, atom1, atom26, atom28, atom30, atom32, atom34, atom35, atom39] (by rfl)]
  simp only [prod_cons, factors_atom26, factors_atom28, factors_atom30, factors_atom32, factors_atom34, factors_atom35, factors_atom39, prod_nil, mul_assoc, mul_one]

private theorem signedFactor_correct :
    decode atom41 = Polynomial.C (swapSign r * swapSign c) * decode factor := by
  rw [← decode_scale]
  exact same_sound (by rfl)

private theorem products : decode (diagProd diagonal) * Polynomial.C (swapSign r * swapSign c) *
      decode factor = decode (diagProd (fun i => sparseEntry (lower i) i)) *
        decode (diagProd (fun i => upper i i)) := by
  rw [mul_assoc, ← signedFactor_correct, diagonal_d, diagonal_l, diagonal_u, factors_atom41]
  rw [← prod_decode_append, ← prod_decode_append]
  have left_decomp :
      ([atom0, atom0, atom0, atom0, atom1, atom2, atom1, atom3, atom5, atom3, atom6, atom2, atom3, atom6, atom8, atom10, atom11, atom3, atom6, atom8, atom12, atom2, atom3, atom6, atom8, atom12, atom14, atom1, atom3, atom6, atom8, atom12, atom14, atom16, atom40, atom36, atom37, atom38] : List Coeffs).Perm
        (([1, 1, 1, 1, 6, 12, 6, 30, 12, 24, 12, 6, -144] : List ℤ).map (fun v => [v]) ++ [atom11, atom12, atom12, atom12, atom14, atom14, atom16, atom3, atom3, atom3, atom3, atom3, atom3, atom36, atom37, atom38, atom6, atom6, atom6, atom6, atom6, atom8, atom8, atom8, atom8]) := by decide
  have right_decomp :
      ([atom0, atom0, atom0, atom0, atom18, atom0, atom0, atom19, atom3, atom3, atom6, atom18, atom3, atom6, atom8, atom18, atom3, atom6, atom8, atom12, atom1, atom3, atom6, atom8, atom12, atom14, atom1, atom1, atom1, atom2, atom1, atom25, atom3, atom27, atom6, atom29, atom8, atom31, atom11, atom12, atom33, atom14, atom33, atom16, atom33, atom36, atom37, atom38] : List Coeffs).Perm
        (([1, 1, 1, 1, 2, 1, 1, 3, 2, 2, 6, 6, 6, 6, 12, 6, -12, -10, -24, -6, -1, -1, -1] : List ℤ).map (fun v => [v]) ++ [atom11, atom12, atom12, atom12, atom14, atom14, atom16, atom3, atom3, atom3, atom3, atom3, atom3, atom36, atom37, atom38, atom6, atom6, atom6, atom6, atom6, atom8, atom8, atom8, atom8]) := by decide
  change decode (prod [atom0, atom0, atom0, atom0, atom1, atom2, atom1, atom3, atom5, atom3, atom6, atom2, atom3, atom6, atom8, atom10, atom11, atom3, atom6, atom8, atom12, atom2, atom3, atom6, atom8, atom12, atom14, atom1, atom3, atom6, atom8, atom12, atom14, atom16, atom40, atom36, atom37, atom38]) = decode (prod [atom0, atom0, atom0, atom0, atom18, atom0, atom0, atom19, atom3, atom3, atom6, atom18, atom3, atom6, atom8, atom18, atom3, atom6, atom8, atom12, atom1, atom3, atom6, atom8, atom12, atom14, atom1, atom1, atom1, atom2, atom1, atom25, atom3, atom27, atom6, atom29, atom8, atom31, atom11, atom12, atom33, atom14, atom33, atom16, atom33, atom36, atom37, atom38])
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

theorem determinant : (matrix input).det = decode factor :=
  det_of_scaled_LU_algebraic input upper lower factor diagonal r c
    nonzero_diagonal is_lower is_upper (fun i j => entries i j) products

#print axioms determinant

end PaperI.FiniteSlopes.Block8W11
