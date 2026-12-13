import PaperILean.FiniteSlopesBlock9W16Rows0

namespace PaperI.FiniteSlopes.Block9W16
open DetCertificate

private theorem nonzero_diagonal : same (diagProd diagonal) [] = false := by decide

private noncomputable def atom0 : Coeffs := [1]

private noncomputable def atom1 : Coeffs := [3, 20, 15]

private noncomputable def atom2 : Coeffs := [7]

private noncomputable def atom3 : Coeffs := [-9, -40, 255, 1260, 1750]

private noncomputable def atom4 : Coeffs := [-189, -2100, -1190, 57960, 239925, 377300, 183750]

private noncomputable def atom5 : Coeffs := [8]

private noncomputable def atom6 : Coeffs := [1, 21, 70, 35]

private noncomputable def atom7 : Coeffs := [1, 69, 870, 3535, 5250, 1050, 700]

private noncomputable def atom8 : Coeffs := [-216, -21840, -733384, -11550480, -91866040, -279701840, 1221396000, 15999429600, 75567954000, 207359460000, 356581533000, 383573470000, 250335120000, 100802800000, 28571900000, 5145000000]

private noncomputable def atom9 : Coeffs := [21, 140, 105]

private noncomputable def atom10 : Coeffs := [2]

private noncomputable def atom11 : Coeffs := [-54, -1734, -16720, -34470, 371510, 2694650, 7694400, 11047750, 7448000, 1837500]

private noncomputable def atom12 : Coeffs := [-72, -320, 2040, 10080, 14000]

private noncomputable def atom13 : Coeffs := [-1]

private noncomputable def atom14 : Coeffs := [-1, -90, -2389, -26670, -142800, -389200, -513975, -271950, -85750, -24500]

private noncomputable def atom15 : Coeffs := [1, 30, 90, 20]

private noncomputable def atom16 : Coeffs := [-1, -7, -266, -385, -3430, 2450, -4900, 2450]

private noncomputable def atom17 : Coeffs := [-1, -37, -566, -9015, -39060, -140420, -247800, 7350, -318500, 122500, 49000]

private noncomputable def atom18 : Coeffs := [-14]

private noncomputable def atom19 : Coeffs := [14, 812, 19782, 329364, 3770060, 22561560, 87448830, 229501300, 313947900, 206143000, 271827500, 21609000, -108045000, -24010000]

private theorem factors_atom4 :
    decode atom4 = decode (prod [atom2, atom1, atom3]) :=
  same_sound (show same atom4 (prod [atom2, atom1, atom3]) = true from rfl)

private theorem factors_atom8 :
    decode atom8 = decode (prod [atom5, atom1, atom6, atom3, atom7]) :=
  same_sound (show same atom8 (prod [atom5, atom1, atom6, atom3, atom7]) = true from rfl)

private theorem factors_atom9 :
    decode atom9 = decode (prod [atom2, atom1]) :=
  same_sound (show same atom9 (prod [atom2, atom1]) = true from rfl)

private theorem factors_atom11 :
    decode atom11 = decode (prod [atom10, atom1, atom6, atom3]) :=
  same_sound (show same atom11 (prod [atom10, atom1, atom6, atom3]) = true from rfl)

private theorem factors_atom12 :
    decode atom12 = decode (prod [atom5, atom3]) :=
  same_sound (show same atom12 (prod [atom5, atom3]) = true from rfl)

private theorem factors_atom14 :
    decode atom14 = decode (prod [atom13, atom6, atom7]) :=
  same_sound (show same atom14 (prod [atom13, atom6, atom7]) = true from rfl)

private theorem factors_atom17 :
    decode atom17 = decode (prod [atom15, atom16]) :=
  same_sound (show same atom17 (prod [atom15, atom16]) = true from rfl)

private theorem factors_atom19 :
    decode atom19 = decode (prod [atom18, atom15, atom6, atom16]) :=
  same_sound (show same atom19 (prod [atom18, atom15, atom6, atom16]) = true from rfl)

private theorem diagonal_d :
    decode (diagProd diagonal) = decode (prod [atom0, atom1, atom2, atom1, atom3, atom5, atom1, atom6, atom3, atom7]) := by
  rw [decode_diagProd_eq_of_checked_factors _ [atom0, atom1, atom4, atom8] (by rfl)]
  simp only [prod_cons, factors_atom4, factors_atom8, prod_nil, mul_assoc, mul_one]

private theorem diagonal_l :
    decode (diagProd (fun i => sparseEntry (lower i) i)) = decode (prod [atom0, atom0, atom2, atom1, atom10, atom1, atom6, atom3]) := by
  rw [decode_diagProd_eq_of_checked_factors _ [atom0, atom0, atom9, atom11] (by rfl)]
  simp only [prod_cons, factors_atom9, factors_atom11, prod_nil, mul_assoc, mul_one]

private theorem diagonal_u :
    decode (diagProd (fun i => upper i i)) = decode (prod [atom2, atom1, atom5, atom3, atom13, atom6, atom7, atom15, atom16]) := by
  rw [decode_diagProd_eq_of_checked_factors _ [atom9, atom12, atom14, atom17] (by rfl)]
  simp only [prod_cons, factors_atom9, factors_atom12, factors_atom14, factors_atom17, prod_nil, mul_assoc, mul_one]

private theorem signedFactor_correct :
    decode atom19 = Polynomial.C (swapSign r * swapSign c) * decode factor := by
  rw [← decode_scale]
  exact same_sound (by rfl)

private theorem products : decode (diagProd diagonal) * Polynomial.C (swapSign r * swapSign c) *
      decode factor = decode (diagProd (fun i => sparseEntry (lower i) i)) *
        decode (diagProd (fun i => upper i i)) := by
  rw [mul_assoc, ← signedFactor_correct, diagonal_d, diagonal_l, diagonal_u, factors_atom19]
  rw [← prod_decode_append, ← prod_decode_append]
  have left_decomp :
      ([atom0, atom1, atom2, atom1, atom3, atom5, atom1, atom6, atom3, atom7, atom18, atom15, atom6, atom16] : List Coeffs).Perm
        (([1, 7, 8, -14] : List ℤ).map (fun v => [v]) ++ [atom1, atom1, atom1, atom15, atom16, atom3, atom3, atom6, atom6, atom7]) := by decide
  have right_decomp :
      ([atom0, atom0, atom2, atom1, atom10, atom1, atom6, atom3, atom2, atom1, atom5, atom3, atom13, atom6, atom7, atom15, atom16] : List Coeffs).Perm
        (([1, 1, 7, 2, 7, 8, -1] : List ℤ).map (fun v => [v]) ++ [atom1, atom1, atom1, atom15, atom16, atom3, atom3, atom6, atom6, atom7]) := by decide
  change decode (prod [atom0, atom1, atom2, atom1, atom3, atom5, atom1, atom6, atom3, atom7, atom18, atom15, atom6, atom16]) = decode (prod [atom0, atom0, atom2, atom1, atom10, atom1, atom6, atom3, atom2, atom1, atom5, atom3, atom13, atom6, atom7, atom15, atom16])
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

theorem determinant : (matrix input).det = decode factor :=
  det_of_scaled_LU_algebraic input upper lower factor diagonal r c
    nonzero_diagonal is_lower is_upper (fun i j => entries i j) products

#print axioms determinant

end PaperI.FiniteSlopes.Block9W16
