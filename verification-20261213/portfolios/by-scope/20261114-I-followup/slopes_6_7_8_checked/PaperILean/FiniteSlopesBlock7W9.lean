import PaperILean.FiniteSlopesBlock7W9Rows0

namespace PaperI.FiniteSlopes.Block7W9
open DetCertificate

private theorem nonzero_diagonal : same (diagProd diagonal) [] = false := by decide

private noncomputable def atom0 : Coeffs := [1]

private noncomputable def atom1 : Coeffs := [2]

private noncomputable def atom2 : Coeffs := [6]

private noncomputable def atom3 : Coeffs := [-1, 2]

private noncomputable def atom4 : Coeffs := [-2, 4]

private noncomputable def atom5 : Coeffs := [-3, 6, -7, 5]

private noncomputable def atom6 : Coeffs := [6, -24, 38, -38, 20]

private noncomputable def atom7 : Coeffs := [12]

private noncomputable def atom8 : Coeffs := [0, 1]

private noncomputable def atom9 : Coeffs := [0, 0, 0, 36, -144, 228, -228, 120]

private noncomputable def atom10 : Coeffs := [2, -7, -2, 25, -46, 6]

private noncomputable def atom11 : Coeffs := [0, 0, 0, 72, -540, 1392, -864, -3876, 12156, -17292, 14856, -6888, 720]

private noncomputable def atom12 : Coeffs := [0, 0, 0, 6, -24, 38, -38, 20]

private noncomputable def atom13 : Coeffs := [-6]

private noncomputable def atom14 : Coeffs := [-2]

private noncomputable def atom15 : Coeffs := [6, -12, 14, -10]

private noncomputable def atom16 : Coeffs := [1, -3, 1]

private noncomputable def atom17 : Coeffs := [0, 0, 0, -6, 18, -6]

private noncomputable def atom18 : Coeffs := [-4, 14, 4, -50, 92, -12]

private noncomputable def atom19 : Coeffs := [-1, -3, -18, 9]

private noncomputable def atom20 : Coeffs := [1, -8, 24, -32, 20, 0, 16]

private noncomputable def atom21 : Coeffs := [-1, 5, -18, 113, -428, 732, -664, 132, -288, 144]

private noncomputable def atom22 : Coeffs := [64]

private noncomputable def atom23 : Coeffs := [-64, 512, -2176, 11008, -50240, 136256, -210432, 182784, -86272, 72960, -46080, 9216]

private theorem factors_atom4 :
    decode atom4 = decode (prod [atom1, atom3]) :=
  same_sound (show same atom4 (prod [atom1, atom3]) = true from rfl)

private theorem factors_atom6 :
    decode atom6 = decode (prod [atom1, atom3, atom5]) :=
  same_sound (show same atom6 (prod [atom1, atom3, atom5]) = true from rfl)

private theorem factors_atom9 :
    decode atom9 = decode (prod [atom7, atom3, atom8, atom8, atom8, atom5]) :=
  same_sound (show same atom9 (prod [atom7, atom3, atom8, atom8, atom8, atom5]) = true from rfl)

private theorem factors_atom11 :
    decode atom11 = decode (prod [atom7, atom3, atom8, atom8, atom8, atom5, atom10]) :=
  same_sound (show same atom11 (prod [atom7, atom3, atom8, atom8, atom8, atom5, atom10]) = true from rfl)

private theorem factors_atom12 :
    decode atom12 = decode (prod [atom1, atom3, atom8, atom8, atom8, atom5]) :=
  same_sound (show same atom12 (prod [atom1, atom3, atom8, atom8, atom8, atom5]) = true from rfl)

private theorem factors_atom15 :
    decode atom15 = decode (prod [atom14, atom5]) :=
  same_sound (show same atom15 (prod [atom14, atom5]) = true from rfl)

private theorem factors_atom17 :
    decode atom17 = decode (prod [atom13, atom8, atom8, atom8, atom16]) :=
  same_sound (show same atom17 (prod [atom13, atom8, atom8, atom8, atom16]) = true from rfl)

private theorem factors_atom18 :
    decode atom18 = decode (prod [atom14, atom10]) :=
  same_sound (show same atom18 (prod [atom14, atom10]) = true from rfl)

private theorem factors_atom21 :
    decode atom21 = decode (prod [atom19, atom20]) :=
  same_sound (show same atom21 (prod [atom19, atom20]) = true from rfl)

private theorem factors_atom23 :
    decode atom23 = decode (prod [atom22, atom16, atom19, atom20]) :=
  same_sound (show same atom23 (prod [atom22, atom16, atom19, atom20]) = true from rfl)

private theorem diagonal_d :
    decode (diagProd diagonal) = decode (prod [atom0, atom0, atom0, atom0, atom1, atom0, atom2, atom2, atom1, atom3, atom1, atom3, atom5, atom7, atom3, atom8, atom8, atom8, atom5, atom7, atom3, atom8, atom8, atom8, atom5, atom10]) := by
  rw [decode_diagProd_eq_of_checked_factors _ [atom0, atom0, atom0, atom0, atom1, atom0, atom2, atom2, atom4, atom6, atom9, atom11] (by rfl)]
  simp only [prod_cons, factors_atom4, factors_atom6, factors_atom9, factors_atom11, prod_nil, mul_assoc, mul_one]

private theorem diagonal_l :
    decode (diagProd (fun i => sparseEntry (lower i) i)) = decode (prod [atom0, atom0, atom0, atom0, atom1, atom0, atom1, atom1, atom1, atom3, atom1, atom3, atom5, atom1, atom3, atom8, atom8, atom8, atom5]) := by
  rw [decode_diagProd_eq_of_checked_factors _ [atom0, atom0, atom0, atom0, atom1, atom0, atom1, atom1, atom1, atom3, atom6, atom12] (by rfl)]
  simp only [prod_cons, factors_atom6, factors_atom12, prod_nil, mul_assoc, mul_one]

private theorem diagonal_u :
    decode (diagProd (fun i => upper i i)) = decode (prod [atom1, atom1, atom1, atom2, atom0, atom2, atom13, atom3, atom14, atom5, atom13, atom8, atom8, atom8, atom16, atom14, atom10, atom19, atom20]) := by
  rw [decode_diagProd_eq_of_checked_factors _ [atom1, atom1, atom1, atom2, atom0, atom2, atom13, atom3, atom15, atom17, atom18, atom21] (by rfl)]
  simp only [prod_cons, factors_atom15, factors_atom17, factors_atom18, factors_atom21, prod_nil, mul_assoc, mul_one]

private theorem signedFactor_correct :
    decode atom23 = Polynomial.C (swapSign r * swapSign c) * decode factor := by
  rw [← decode_scale]
  exact same_sound (by rfl)

private theorem products : decode (diagProd diagonal) * Polynomial.C (swapSign r * swapSign c) *
      decode factor = decode (diagProd (fun i => sparseEntry (lower i) i)) *
        decode (diagProd (fun i => upper i i)) := by
  rw [mul_assoc, ← signedFactor_correct, diagonal_d, diagonal_l, diagonal_u, factors_atom23]
  rw [← prod_decode_append, ← prod_decode_append]
  have left_decomp :
      ([atom0, atom0, atom0, atom0, atom1, atom0, atom2, atom2, atom1, atom3, atom1, atom3, atom5, atom7, atom3, atom8, atom8, atom8, atom5, atom7, atom3, atom8, atom8, atom8, atom5, atom10, atom22, atom16, atom19, atom20] : List Coeffs).Perm
        (([1, 1, 1, 1, 2, 1, 6, 6, 2, 2, 12, 12, 64] : List ℤ).map (fun v => [v]) ++ [atom10, atom16, atom19, atom20, atom3, atom3, atom3, atom3, atom5, atom5, atom5, atom8, atom8, atom8, atom8, atom8, atom8]) := by decide
  have right_decomp :
      ([atom0, atom0, atom0, atom0, atom1, atom0, atom1, atom1, atom1, atom3, atom1, atom3, atom5, atom1, atom3, atom8, atom8, atom8, atom5, atom1, atom1, atom1, atom2, atom0, atom2, atom13, atom3, atom14, atom5, atom13, atom8, atom8, atom8, atom16, atom14, atom10, atom19, atom20] : List Coeffs).Perm
        (([1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 6, 1, 6, -6, -2, -6, -2] : List ℤ).map (fun v => [v]) ++ [atom10, atom16, atom19, atom20, atom3, atom3, atom3, atom3, atom5, atom5, atom5, atom8, atom8, atom8, atom8, atom8, atom8]) := by decide
  change decode (prod [atom0, atom0, atom0, atom0, atom1, atom0, atom2, atom2, atom1, atom3, atom1, atom3, atom5, atom7, atom3, atom8, atom8, atom8, atom5, atom7, atom3, atom8, atom8, atom8, atom5, atom10, atom22, atom16, atom19, atom20]) = decode (prod [atom0, atom0, atom0, atom0, atom1, atom0, atom1, atom1, atom1, atom3, atom1, atom3, atom5, atom1, atom3, atom8, atom8, atom8, atom5, atom1, atom1, atom1, atom2, atom0, atom2, atom13, atom3, atom14, atom5, atom13, atom8, atom8, atom8, atom16, atom14, atom10, atom19, atom20])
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

end PaperI.FiniteSlopes.Block7W9
