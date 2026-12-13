import PaperILean.FiniteSlopesBlock9W15Rows0

namespace PaperI.FiniteSlopes.Block9W15
open DetCertificate

private theorem nonzero_diagonal : same (diagProd diagonal) [] = false := by decide

private noncomputable def atom0 : Coeffs := [1]

private noncomputable def atom1 : Coeffs := [2, 3]

private noncomputable def atom2 : Coeffs := [1, 9, 25]

private noncomputable def atom3 : Coeffs := [2, 21, 77, 75]

private noncomputable def atom4 : Coeffs := [12]

private noncomputable def atom5 : Coeffs := [22, 253, 1110, 2590, 1800]

private noncomputable def atom6 : Coeffs := [528, 11616, 110724, 595452, 1949220, 3845760, 3994200, 1620000]

private noncomputable def atom7 : Coeffs := [20]

private noncomputable def atom8 : Coeffs := [-17, -278, -1610, -4120, -7825, -15700, -600, 18000, 4500]

private noncomputable def atom9 : Coeffs := [-14960, -573760, -9936060, -102968460, -714879260, -3535510800, -12962720700, -36259386500, -78636277500, -130120162000, -147100975000, -66545670000, 83607750000, 147049200000, 78556500000, 12150000000]

private noncomputable def atom10 : Coeffs := [210]

private noncomputable def atom11 : Coeffs := [-1, -70, -1915, -25340, -164600, -636350, -1463875, -2904250, -3736000, -578750, 3141250, 2800000, 262500]

private noncomputable def atom12 : Coeffs := [157080, 17020080, 826850430, 23901459330, 461493067980, 6368272179150, 65742077709000, 524831729760450, 3323152725212250, 17032545643585500, 71873436387742500, 253151217314467500, 751191835283951250, 1882693285162068750, 3957333901596206250, 6833894352728625000, 9260054254792687500, 8670130914579750000, 2488416115742812500, -8554970411400000000, -17542358921718750000, -15737121238650000000, -3949968574125000000, 6170795260875000000, 7070895168750000000, 3115610426250000000, 573731353125000000, 33488437500000000]

private noncomputable def atom13 : Coeffs := [6]

private noncomputable def atom14 : Coeffs := [12, 126, 462, 450]

private noncomputable def atom15 : Coeffs := [4]

private noncomputable def atom16 : Coeffs := [176, 3872, 36908, 198484, 649740, 1281920, 1331400, 540000]

private noncomputable def atom17 : Coeffs := [30]

private noncomputable def atom18 : Coeffs := [-22440, -860640, -14904090, -154452690, -1072318890, -5303266200, -19444081050, -54389079750, -117954416250, -195180243000, -220651462500, -99818505000, 125411625000, 220573800000, 117834750000, 18225000000]

private noncomputable def atom19 : Coeffs := [10]

private noncomputable def atom20 : Coeffs := [20, 30]

private noncomputable def atom21 : Coeffs := [42]

private noncomputable def atom22 : Coeffs := [42, 378, 1050]

private noncomputable def atom23 : Coeffs := [-6]

private noncomputable def atom24 : Coeffs := [-132, -1518, -6660, -15540, -10800]

private noncomputable def atom25 : Coeffs := [-2]

private noncomputable def atom26 : Coeffs := [34, 556, 3220, 8240, 15650, 31400, 1200, -36000, -9000]

private noncomputable def atom27 : Coeffs := [2]

private noncomputable def atom28 : Coeffs := [-1, -15, -160, -200, -300, 100]

private noncomputable def atom29 : Coeffs := [1, 12, 126, 1120, 9045, 4500, 57050, 58800, 15750, -245000, 367500, 0, 30625]

private noncomputable def atom30 : Coeffs := [-2, -54, -932, -10260, -97410, -696150, -3664700, -7533900, -27054500, -42509500, -55275000, 37205000, -17351250, 2231250, -279300000, 61250000, -18375000, 6125000]

private noncomputable def atom31 : Coeffs := [144]

private noncomputable def atom32 : Coeffs := [-144, -3888, -67104, -738720, -7013520, -50122800, -263858400, -542440800, -1947924000, -3060684000, -3979800000, 2678760000, -1249290000, 160650000, -20109600000, 4410000000, -1323000000, 441000000]

private theorem factors_atom3 :
    decode atom3 = decode (prod [atom1, atom2]) :=
  same_sound (show same atom3 (prod [atom1, atom2]) = true from rfl)

private theorem factors_atom6 :
    decode atom6 = decode (prod [atom4, atom1, atom2, atom5]) :=
  same_sound (show same atom6 (prod [atom4, atom1, atom2, atom5]) = true from rfl)

private theorem factors_atom9 :
    decode atom9 = decode (prod [atom7, atom1, atom2, atom5, atom8]) :=
  same_sound (show same atom9 (prod [atom7, atom1, atom2, atom5, atom8]) = true from rfl)

private theorem factors_atom12 :
    decode atom12 = decode (prod [atom10, atom1, atom2, atom5, atom8, atom11]) :=
  same_sound (show same atom12 (prod [atom10, atom1, atom2, atom5, atom8, atom11]) = true from rfl)

private theorem factors_atom14 :
    decode atom14 = decode (prod [atom13, atom1, atom2]) :=
  same_sound (show same atom14 (prod [atom13, atom1, atom2]) = true from rfl)

private theorem factors_atom16 :
    decode atom16 = decode (prod [atom15, atom1, atom2, atom5]) :=
  same_sound (show same atom16 (prod [atom15, atom1, atom2, atom5]) = true from rfl)

private theorem factors_atom18 :
    decode atom18 = decode (prod [atom17, atom1, atom2, atom5, atom8]) :=
  same_sound (show same atom18 (prod [atom17, atom1, atom2, atom5, atom8]) = true from rfl)

private theorem factors_atom20 :
    decode atom20 = decode (prod [atom19, atom1]) :=
  same_sound (show same atom20 (prod [atom19, atom1]) = true from rfl)

private theorem factors_atom22 :
    decode atom22 = decode (prod [atom21, atom2]) :=
  same_sound (show same atom22 (prod [atom21, atom2]) = true from rfl)

private theorem factors_atom24 :
    decode atom24 = decode (prod [atom23, atom5]) :=
  same_sound (show same atom24 (prod [atom23, atom5]) = true from rfl)

private theorem factors_atom26 :
    decode atom26 = decode (prod [atom25, atom8]) :=
  same_sound (show same atom26 (prod [atom25, atom8]) = true from rfl)

private theorem factors_atom30 :
    decode atom30 = decode (prod [atom27, atom28, atom29]) :=
  same_sound (show same atom30 (prod [atom27, atom28, atom29]) = true from rfl)

private theorem factors_atom32 :
    decode atom32 = decode (prod [atom31, atom28, atom29]) :=
  same_sound (show same atom32 (prod [atom31, atom28, atom29]) = true from rfl)

private theorem diagonal_d :
    decode (diagProd diagonal) = decode (prod [atom0, atom1, atom1, atom2, atom4, atom1, atom2, atom5, atom7, atom1, atom2, atom5, atom8, atom10, atom1, atom2, atom5, atom8, atom11]) := by
  rw [decode_diagProd_eq_of_checked_factors _ [atom0, atom1, atom3, atom6, atom9, atom12] (by rfl)]
  simp only [prod_cons, factors_atom3, factors_atom6, factors_atom9, factors_atom12, prod_nil, mul_assoc, mul_one]

private theorem diagonal_l :
    decode (diagProd (fun i => sparseEntry (lower i) i)) = decode (prod [atom0, atom0, atom1, atom13, atom1, atom2, atom15, atom1, atom2, atom5, atom17, atom1, atom2, atom5, atom8]) := by
  rw [decode_diagProd_eq_of_checked_factors _ [atom0, atom0, atom1, atom14, atom16, atom18] (by rfl)]
  simp only [prod_cons, factors_atom14, factors_atom16, factors_atom18, prod_nil, mul_assoc, mul_one]

private theorem diagonal_u :
    decode (diagProd (fun i => upper i i)) = decode (prod [atom19, atom1, atom21, atom2, atom23, atom5, atom25, atom8, atom11, atom27, atom28, atom29]) := by
  rw [decode_diagProd_eq_of_checked_factors _ [atom20, atom22, atom24, atom26, atom11, atom30] (by rfl)]
  simp only [prod_cons, factors_atom20, factors_atom22, factors_atom24, factors_atom26, factors_atom30, prod_nil, mul_assoc, mul_one]

private theorem signedFactor_correct :
    decode atom32 = Polynomial.C (swapSign r * swapSign c) * decode factor := by
  rw [← decode_scale]
  exact same_sound (by rfl)

private theorem products : decode (diagProd diagonal) * Polynomial.C (swapSign r * swapSign c) *
      decode factor = decode (diagProd (fun i => sparseEntry (lower i) i)) *
        decode (diagProd (fun i => upper i i)) := by
  rw [mul_assoc, ← signedFactor_correct, diagonal_d, diagonal_l, diagonal_u, factors_atom32]
  rw [← prod_decode_append, ← prod_decode_append]
  have left_decomp :
      ([atom0, atom1, atom1, atom2, atom4, atom1, atom2, atom5, atom7, atom1, atom2, atom5, atom8, atom10, atom1, atom2, atom5, atom8, atom11, atom31, atom28, atom29] : List Coeffs).Perm
        (([1, 12, 20, 210, 144] : List ℤ).map (fun v => [v]) ++ [atom1, atom1, atom1, atom1, atom1, atom11, atom2, atom2, atom2, atom2, atom28, atom29, atom5, atom5, atom5, atom8, atom8]) := by decide
  have right_decomp :
      ([atom0, atom0, atom1, atom13, atom1, atom2, atom15, atom1, atom2, atom5, atom17, atom1, atom2, atom5, atom8, atom19, atom1, atom21, atom2, atom23, atom5, atom25, atom8, atom11, atom27, atom28, atom29] : List Coeffs).Perm
        (([1, 1, 6, 4, 30, 10, 42, -6, -2, 2] : List ℤ).map (fun v => [v]) ++ [atom1, atom1, atom1, atom1, atom1, atom11, atom2, atom2, atom2, atom2, atom28, atom29, atom5, atom5, atom5, atom8, atom8]) := by decide
  change decode (prod [atom0, atom1, atom1, atom2, atom4, atom1, atom2, atom5, atom7, atom1, atom2, atom5, atom8, atom10, atom1, atom2, atom5, atom8, atom11, atom31, atom28, atom29]) = decode (prod [atom0, atom0, atom1, atom13, atom1, atom2, atom15, atom1, atom2, atom5, atom17, atom1, atom2, atom5, atom8, atom19, atom1, atom21, atom2, atom23, atom5, atom25, atom8, atom11, atom27, atom28, atom29])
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

end PaperI.FiniteSlopes.Block9W15
