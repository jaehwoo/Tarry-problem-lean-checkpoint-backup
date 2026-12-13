import PaperILean.FiniteSlopesBlock7W10Rows0

namespace PaperI.FiniteSlopes.Block7W10
open DetCertificate

private theorem nonzero_diagonal : same (diagProd diagonal) [] = false := by decide

private noncomputable def atom0 : Coeffs := [1]

private noncomputable def atom1 : Coeffs := [6]

private noncomputable def atom2 : Coeffs := [2]

private noncomputable def atom3 : Coeffs := [12]

private noncomputable def atom4 : Coeffs := [-3, 2]

private noncomputable def atom5 : Coeffs := [-36, 24]

private noncomputable def atom6 : Coeffs := [120]

private noncomputable def atom7 : Coeffs := [1, 1]

private noncomputable def atom8 : Coeffs := [-360, -120, 240]

private noncomputable def atom9 : Coeffs := [-13, 44, 52, 120, 180]

private noncomputable def atom10 : Coeffs := [468, -1428, -2712, -3888, -6672, 720, 4320]

private noncomputable def atom11 : Coeffs := [2, -16, -37, 76, 520, 1216, 876, 720, 2160]

private noncomputable def atom12 : Coeffs := [936, -10344, 108, 124020, 284040, -127536, -2788224, -6836352, -10695360, -15853440, -11380032, -7318080, -10108800, 4665600, 9331200]

private noncomputable def atom13 : Coeffs := [4]

private noncomputable def atom14 : Coeffs := [-18, 12]

private noncomputable def atom15 : Coeffs := [-36, -12, 24]

private noncomputable def atom16 : Coeffs := [3]

private noncomputable def atom17 : Coeffs := [117, -357, -678, -972, -1668, 180, 1080]

private noncomputable def atom18 : Coeffs := [-8]

private noncomputable def atom19 : Coeffs := [-6]

private noncomputable def atom20 : Coeffs := [18, -12]

private noncomputable def atom21 : Coeffs := [10]

private noncomputable def atom22 : Coeffs := [10, 10]

private noncomputable def atom23 : Coeffs := [-26, 88, 104, 240, 360]

private noncomputable def atom24 : Coeffs := [-1]

private noncomputable def atom25 : Coeffs := [1, -3, 6]

private noncomputable def atom26 : Coeffs := [1, 12, 6]

private noncomputable def atom27 : Coeffs := [-1, 0, -6, 4]

private noncomputable def atom28 : Coeffs := [-1, 6, -12, -20, 60]

private noncomputable def atom29 : Coeffs := [-1, -4, 57, -280, 524, -768, -544, 5312, -13680, 9024, 29808, -5760, -8640]

private noncomputable def atom30 : Coeffs := [-72]

private noncomputable def atom31 : Coeffs := [-72, -288, 4104, -20160, 37728, -55296, -39168, 382464, -984960, 649728, 2146176, -414720, -622080]

private theorem factors_atom5 :
    decode atom5 = decode (prod [atom3, atom4]) :=
  same_sound (show same atom5 (prod [atom3, atom4]) = true from rfl)

private theorem factors_atom8 :
    decode atom8 = decode (prod [atom6, atom7, atom4]) :=
  same_sound (show same atom8 (prod [atom6, atom7, atom4]) = true from rfl)

private theorem factors_atom10 :
    decode atom10 = decode (prod [atom3, atom7, atom4, atom9]) :=
  same_sound (show same atom10 (prod [atom3, atom7, atom4, atom9]) = true from rfl)

private theorem factors_atom12 :
    decode atom12 = decode (prod [atom3, atom7, atom4, atom9, atom11]) :=
  same_sound (show same atom12 (prod [atom3, atom7, atom4, atom9, atom11]) = true from rfl)

private theorem factors_atom14 :
    decode atom14 = decode (prod [atom1, atom4]) :=
  same_sound (show same atom14 (prod [atom1, atom4]) = true from rfl)

private theorem factors_atom15 :
    decode atom15 = decode (prod [atom3, atom7, atom4]) :=
  same_sound (show same atom15 (prod [atom3, atom7, atom4]) = true from rfl)

private theorem factors_atom17 :
    decode atom17 = decode (prod [atom16, atom7, atom4, atom9]) :=
  same_sound (show same atom17 (prod [atom16, atom7, atom4, atom9]) = true from rfl)

private theorem factors_atom20 :
    decode atom20 = decode (prod [atom19, atom4]) :=
  same_sound (show same atom20 (prod [atom19, atom4]) = true from rfl)

private theorem factors_atom22 :
    decode atom22 = decode (prod [atom21, atom7]) :=
  same_sound (show same atom22 (prod [atom21, atom7]) = true from rfl)

private theorem factors_atom23 :
    decode atom23 = decode (prod [atom2, atom9]) :=
  same_sound (show same atom23 (prod [atom2, atom9]) = true from rfl)

private theorem factors_atom29 :
    decode atom29 = decode (prod [atom24, atom7, atom25, atom26, atom27, atom28]) :=
  same_sound (show same atom29 (prod [atom24, atom7, atom25, atom26, atom27, atom28]) = true from rfl)

private theorem factors_atom31 :
    decode atom31 = decode (prod [atom30, atom7, atom25, atom26, atom27, atom28]) :=
  same_sound (show same atom31 (prod [atom30, atom7, atom25, atom26, atom27, atom28]) = true from rfl)

private theorem diagonal_d :
    decode (diagProd diagonal) = decode (prod [atom0, atom0, atom1, atom2, atom2, atom3, atom4, atom6, atom7, atom4, atom3, atom7, atom4, atom9, atom3, atom7, atom4, atom9, atom11]) := by
  rw [decode_diagProd_eq_of_checked_factors _ [atom0, atom0, atom1, atom2, atom2, atom5, atom8, atom10, atom12] (by rfl)]
  simp only [prod_cons, factors_atom5, factors_atom8, factors_atom10, factors_atom12, prod_nil, mul_assoc, mul_one]

private theorem diagonal_l :
    decode (diagProd (fun i => sparseEntry (lower i) i)) = decode (prod [atom0, atom0, atom1, atom2, atom0, atom13, atom1, atom4, atom3, atom7, atom4, atom16, atom7, atom4, atom9]) := by
  rw [decode_diagProd_eq_of_checked_factors _ [atom0, atom0, atom1, atom2, atom0, atom13, atom14, atom15, atom17] (by rfl)]
  simp only [prod_cons, factors_atom14, factors_atom15, factors_atom17, prod_nil, mul_assoc, mul_one]

private theorem diagonal_u :
    decode (diagProd (fun i => upper i i)) = decode (prod [atom1, atom1, atom18, atom0, atom19, atom4, atom21, atom7, atom2, atom9, atom11, atom24, atom7, atom25, atom26, atom27, atom28]) := by
  rw [decode_diagProd_eq_of_checked_factors _ [atom1, atom1, atom18, atom0, atom20, atom22, atom23, atom11, atom29] (by rfl)]
  simp only [prod_cons, factors_atom20, factors_atom22, factors_atom23, factors_atom29, prod_nil, mul_assoc, mul_one]

private theorem signedFactor_correct :
    decode atom31 = Polynomial.C (swapSign r * swapSign c) * decode factor := by
  rw [← decode_scale]
  exact same_sound (by rfl)

private theorem products : decode (diagProd diagonal) * Polynomial.C (swapSign r * swapSign c) *
      decode factor = decode (diagProd (fun i => sparseEntry (lower i) i)) *
        decode (diagProd (fun i => upper i i)) := by
  rw [mul_assoc, ← signedFactor_correct, diagonal_d, diagonal_l, diagonal_u, factors_atom31]
  rw [← prod_decode_append, ← prod_decode_append]
  have left_decomp :
      ([atom0, atom0, atom1, atom2, atom2, atom3, atom4, atom6, atom7, atom4, atom3, atom7, atom4, atom9, atom3, atom7, atom4, atom9, atom11, atom30, atom7, atom25, atom26, atom27, atom28] : List Coeffs).Perm
        (([1, 1, 6, 2, 2, 12, 120, 12, 12, -72] : List ℤ).map (fun v => [v]) ++ [atom11, atom25, atom26, atom27, atom28, atom4, atom4, atom4, atom4, atom7, atom7, atom7, atom7, atom9, atom9]) := by decide
  have right_decomp :
      ([atom0, atom0, atom1, atom2, atom0, atom13, atom1, atom4, atom3, atom7, atom4, atom16, atom7, atom4, atom9, atom1, atom1, atom18, atom0, atom19, atom4, atom21, atom7, atom2, atom9, atom11, atom24, atom7, atom25, atom26, atom27, atom28] : List Coeffs).Perm
        (([1, 1, 6, 2, 1, 4, 6, 12, 3, 6, 6, -8, 1, -6, 10, 2, -1] : List ℤ).map (fun v => [v]) ++ [atom11, atom25, atom26, atom27, atom28, atom4, atom4, atom4, atom4, atom7, atom7, atom7, atom7, atom9, atom9]) := by decide
  change decode (prod [atom0, atom0, atom1, atom2, atom2, atom3, atom4, atom6, atom7, atom4, atom3, atom7, atom4, atom9, atom3, atom7, atom4, atom9, atom11, atom30, atom7, atom25, atom26, atom27, atom28]) = decode (prod [atom0, atom0, atom1, atom2, atom0, atom13, atom1, atom4, atom3, atom7, atom4, atom16, atom7, atom4, atom9, atom1, atom1, atom18, atom0, atom19, atom4, atom21, atom7, atom2, atom9, atom11, atom24, atom7, atom25, atom26, atom27, atom28])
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

end PaperI.FiniteSlopes.Block7W10
