import PaperILean.FiniteSlopesBlock9W11Rows0
import PaperILean.FiniteSlopesBlock9W11Rows4
import PaperILean.FiniteSlopesBlock9W11Rows8
import PaperILean.FiniteSlopesBlock9W11Rows12
import PaperILean.FiniteSlopesBlock9W11Rows16

namespace PaperI.FiniteSlopes.Block9W11
open DetCertificate

private theorem nonzero_diagonal : same (diagProd diagonal) [] = false := by decide

private noncomputable def atom0 : Coeffs := [1]

private noncomputable def atom1 : Coeffs := [24]

private noncomputable def atom2 : Coeffs := [6]

private noncomputable def atom3 : Coeffs := [48]

private noncomputable def atom4 : Coeffs := [2]

private noncomputable def atom5 : Coeffs := [5, 3]

private noncomputable def atom6 : Coeffs := [120, 72]

private noncomputable def atom7 : Coeffs := [-1, 3]

private noncomputable def atom8 : Coeffs := [-240, 576, 432]

private noncomputable def atom9 : Coeffs := [-10, 21, 12]

private noncomputable def atom10 : Coeffs := [2400, -10800, 4896, 15984, 5184]

private noncomputable def atom11 : Coeffs := [96]

private noncomputable def atom12 : Coeffs := [-5, 9, 33, -82, 42]

private noncomputable def atom13 : Coeffs := [-24000, 151200, -84960, -1178112, 2531808, -561888, -1867968, 492480, 435456]

private noncomputable def atom14 : Coeffs := [144]

private noncomputable def atom15 : Coeffs := [-23, 54, 150, -397, 9, 810, -774, 24, 72]

private noncomputable def atom16 : Coeffs := [828000, -7160400, 9778320, 82075104, -292254048, -17138736, 1500579504, -2097950544, -1356557760, 5708075184, -3894222528, -1905985728, 3026160000, -170620992, -689575680, 68864256, 47029248]

private noncomputable def atom17 : Coeffs := [288]

private noncomputable def atom18 : Coeffs := [-231, 1900, -6641, 10732, -3202, -15832, 22940, -5736, -6744, 1680]

private noncomputable def atom19 : Coeffs := [-382536000, 6454504800, -42724599840, 112115542752, 158037781536, -1963249547616, 5087078554464, -547096586688, -27851670986976, 65397846457152, -27095954247360, -151436125302048, 313978157771904, -154511948927808, -295703786039040, 510868102249728, -186193535535360, -234585326223360, 243082140811776, -7517697412608, -79383019410432, 22050403697664, 10095401392128, -3785334902784, -402946596864, 158018273280]

private noncomputable def atom20 : Coeffs := [93, -1510, 11646, -53982, 158732, -306762, 434679, -501334, 234786, 709164, -1510860, 1104600, -302760, 25200]

private noncomputable def atom21 : Coeffs := [-35575848000, 1177898306400, -18174704289120, 170760112487136, -1061315428074912, 4332721665750624, -9702146451809376, -5227544331003168, 132255866241337536, -521556938448372576, 1021247140781092896, -302183626568126400, -4457220824182974624, 14779603388674877184, -24457323682408071456, 14994583918640957952, 39010739468622312384, -148265705515240833120, 263393332483953507264, -229866529370960818944, -133925769786747336192, 741854851798371881472, -1037857429807207421184, 455815007177811618816, 707697282227563892736, -1328781158145980734464, 786264054979053376512, 202962204706449567744, -586687157442866700288, 288521361539547365376, 51807183033405026304, -106058578507752554496, 30090445365328035840, 7945404414209040384, -5961237719824465920, 716613810984714240, 201152656781475840, -57995866659225600, 3982060486656000]

private noncomputable def atom22 : Coeffs := [16]

private noncomputable def atom23 : Coeffs := [-80, 192, 144]

private noncomputable def atom24 : Coeffs := [12]

private noncomputable def atom25 : Coeffs := [-3000, 18900, -10620, -147264, 316476, -70236, -233496, 61560, 54432]

private noncomputable def atom26 : Coeffs := [276000, -2386800, 3259440, 27358368, -97418016, -5712912, 500193168, -699316848, -452185920, 1902691728, -1298074176, -635328576, 1008720000, -56873664, -229858560, 22954752, 15676416]

private noncomputable def atom27 : Coeffs := [-8]

private noncomputable def atom28 : Coeffs := [3]

private noncomputable def atom29 : Coeffs := [15, 9]

private noncomputable def atom30 : Coeffs := [-24]

private noncomputable def atom31 : Coeffs := [24, -72]

private noncomputable def atom32 : Coeffs := [-2]

private noncomputable def atom33 : Coeffs := [20, -42, -24]

private noncomputable def atom34 : Coeffs := [-3]

private noncomputable def atom35 : Coeffs := [15, -27, -99, 246, -126]

private noncomputable def atom36 : Coeffs := [-1]

private noncomputable def atom37 : Coeffs := [23, -54, -150, 397, -9, -810, 774, -24, -72]

private noncomputable def atom38 : Coeffs := [462, -3800, 13282, -21464, 6404, 31664, -45880, 11472, 13488, -3360]

private noncomputable def atom39 : Coeffs := [1, 0, 4]

private noncomputable def atom40 : Coeffs := [-1, 5, -6, 1]

private noncomputable def atom41 : Coeffs := [1, -3, 9, 8, 60, -180, 36]

private noncomputable def atom42 : Coeffs := [1, -12, 58, -144, 195, -140, 50, 0, 25]

private noncomputable def atom43 : Coeffs := [-2, 40, -376, 2208, -9144, 29458, -82948, 222988, -566688, 1284886, -2492552, 3973324, -4914898, 4441226, -2782312, 1185480, -476120, 280200, -79200, 7200]

private noncomputable def atom44 : Coeffs := [9216]

private noncomputable def atom45 : Coeffs := [-9216, 184320, -1732608, 10174464, -42135552, 135742464, -382224384, 1027528704, -2611298304, 5920754688, -11485679616, 18309076992, -22647849984, 20465169408, -12820893696, 5462691840, -2193960960, 1291161600, -364953600, 33177600]

private theorem factors_atom6 :
    decode atom6 = decode (prod [atom1, atom5]) :=
  same_sound (show same atom6 (prod [atom1, atom5]) = true from rfl)

private theorem factors_atom8 :
    decode atom8 = decode (prod [atom3, atom7, atom5]) :=
  same_sound (show same atom8 (prod [atom3, atom7, atom5]) = true from rfl)

private theorem factors_atom10 :
    decode atom10 = decode (prod [atom3, atom7, atom5, atom9]) :=
  same_sound (show same atom10 (prod [atom3, atom7, atom5, atom9]) = true from rfl)

private theorem factors_atom13 :
    decode atom13 = decode (prod [atom11, atom7, atom5, atom9, atom12]) :=
  same_sound (show same atom13 (prod [atom11, atom7, atom5, atom9, atom12]) = true from rfl)

private theorem factors_atom16 :
    decode atom16 = decode (prod [atom14, atom7, atom5, atom9, atom12, atom15]) :=
  same_sound (show same atom16 (prod [atom14, atom7, atom5, atom9, atom12, atom15]) = true from rfl)

private theorem factors_atom19 :
    decode atom19 = decode (prod [atom17, atom7, atom5, atom9, atom12, atom15, atom18]) :=
  same_sound (show same atom19 (prod [atom17, atom7, atom5, atom9, atom12, atom15, atom18]) = true from rfl)

private theorem factors_atom21 :
    decode atom21 = decode (prod [atom17, atom7, atom5, atom9, atom12, atom15, atom18, atom20]) :=
  same_sound (show same atom21 (prod [atom17, atom7, atom5, atom9, atom12, atom15, atom18, atom20]) = true from rfl)

private theorem factors_atom23 :
    decode atom23 = decode (prod [atom22, atom7, atom5]) :=
  same_sound (show same atom23 (prod [atom22, atom7, atom5]) = true from rfl)

private theorem factors_atom25 :
    decode atom25 = decode (prod [atom24, atom7, atom5, atom9, atom12]) :=
  same_sound (show same atom25 (prod [atom24, atom7, atom5, atom9, atom12]) = true from rfl)

private theorem factors_atom26 :
    decode atom26 = decode (prod [atom3, atom7, atom5, atom9, atom12, atom15]) :=
  same_sound (show same atom26 (prod [atom3, atom7, atom5, atom9, atom12, atom15]) = true from rfl)

private theorem factors_atom29 :
    decode atom29 = decode (prod [atom28, atom5]) :=
  same_sound (show same atom29 (prod [atom28, atom5]) = true from rfl)

private theorem factors_atom31 :
    decode atom31 = decode (prod [atom30, atom7]) :=
  same_sound (show same atom31 (prod [atom30, atom7]) = true from rfl)

private theorem factors_atom33 :
    decode atom33 = decode (prod [atom32, atom9]) :=
  same_sound (show same atom33 (prod [atom32, atom9]) = true from rfl)

private theorem factors_atom35 :
    decode atom35 = decode (prod [atom34, atom12]) :=
  same_sound (show same atom35 (prod [atom34, atom12]) = true from rfl)

private theorem factors_atom37 :
    decode atom37 = decode (prod [atom36, atom15]) :=
  same_sound (show same atom37 (prod [atom36, atom15]) = true from rfl)

private theorem factors_atom38 :
    decode atom38 = decode (prod [atom32, atom18]) :=
  same_sound (show same atom38 (prod [atom32, atom18]) = true from rfl)

private theorem factors_atom43 :
    decode atom43 = decode (prod [atom4, atom39, atom40, atom41, atom42]) :=
  same_sound (show same atom43 (prod [atom4, atom39, atom40, atom41, atom42]) = true from rfl)

private theorem factors_atom45 :
    decode atom45 = decode (prod [atom44, atom39, atom40, atom41, atom42]) :=
  same_sound (show same atom45 (prod [atom44, atom39, atom40, atom41, atom42]) = true from rfl)

private theorem diagonal_d :
    decode (diagProd diagonal) = decode (prod [atom0, atom0, atom0, atom0, atom0, atom0, atom0, atom1, atom2, atom0, atom3, atom4, atom3, atom1, atom5, atom3, atom7, atom5, atom3, atom7, atom5, atom9, atom11, atom7, atom5, atom9, atom12, atom14, atom7, atom5, atom9, atom12, atom15, atom17, atom7, atom5, atom9, atom12, atom15, atom18, atom17, atom7, atom5, atom9, atom12, atom15, atom18, atom20]) := by
  rw [decode_diagProd_eq_of_checked_factors _ [atom0, atom0, atom0, atom0, atom0, atom0, atom0, atom1, atom2, atom0, atom3, atom4, atom3, atom6, atom8, atom10, atom13, atom16, atom19, atom21] (by rfl)]
  simp only [prod_cons, factors_atom6, factors_atom8, factors_atom10, factors_atom13, factors_atom16, factors_atom19, factors_atom21, prod_nil, mul_assoc, mul_one]

private theorem diagonal_l :
    decode (diagProd (fun i => sparseEntry (lower i) i)) = decode (prod [atom0, atom0, atom0, atom0, atom0, atom0, atom0, atom2, atom2, atom0, atom4, atom4, atom4, atom1, atom5, atom22, atom7, atom5, atom3, atom7, atom5, atom9, atom24, atom7, atom5, atom9, atom12, atom3, atom7, atom5, atom9, atom12, atom15, atom17, atom7, atom5, atom9, atom12, atom15, atom18]) := by
  rw [decode_diagProd_eq_of_checked_factors _ [atom0, atom0, atom0, atom0, atom0, atom0, atom0, atom2, atom2, atom0, atom4, atom4, atom4, atom1, atom5, atom23, atom10, atom25, atom26, atom19] (by rfl)]
  simp only [prod_cons, factors_atom23, factors_atom10, factors_atom25, factors_atom26, factors_atom19, prod_nil, mul_assoc, mul_one]

private theorem diagonal_u :
    decode (diagProd (fun i => upper i i)) = decode (prod [atom4, atom4, atom4, atom2, atom4, atom1, atom2, atom27, atom4, atom1, atom22, atom28, atom28, atom5, atom30, atom7, atom32, atom9, atom34, atom12, atom36, atom15, atom32, atom18, atom20, atom4, atom39, atom40, atom41, atom42]) := by
  rw [decode_diagProd_eq_of_checked_factors _ [atom4, atom4, atom4, atom2, atom4, atom1, atom2, atom27, atom4, atom1, atom22, atom28, atom29, atom31, atom33, atom35, atom37, atom38, atom20, atom43] (by rfl)]
  simp only [prod_cons, factors_atom29, factors_atom31, factors_atom33, factors_atom35, factors_atom37, factors_atom38, factors_atom43, prod_nil, mul_assoc, mul_one]

private theorem signedFactor_correct :
    decode atom45 = Polynomial.C (swapSign r * swapSign c) * decode factor := by
  rw [← decode_scale]
  exact same_sound (by rfl)

private theorem products : decode (diagProd diagonal) * Polynomial.C (swapSign r * swapSign c) *
      decode factor = decode (diagProd (fun i => sparseEntry (lower i) i)) *
        decode (diagProd (fun i => upper i i)) := by
  rw [mul_assoc, ← signedFactor_correct, diagonal_d, diagonal_l, diagonal_u, factors_atom45]
  rw [← prod_decode_append, ← prod_decode_append]
  have left_decomp :
      ([atom0, atom0, atom0, atom0, atom0, atom0, atom0, atom1, atom2, atom0, atom3, atom4, atom3, atom1, atom5, atom3, atom7, atom5, atom3, atom7, atom5, atom9, atom11, atom7, atom5, atom9, atom12, atom14, atom7, atom5, atom9, atom12, atom15, atom17, atom7, atom5, atom9, atom12, atom15, atom18, atom17, atom7, atom5, atom9, atom12, atom15, atom18, atom20, atom44, atom39, atom40, atom41, atom42] : List Coeffs).Perm
        (([1, 1, 1, 1, 1, 1, 1, 24, 6, 1, 48, 2, 48, 24, 48, 48, 96, 144, 288, 288, 9216] : List ℤ).map (fun v => [v]) ++ [atom12, atom12, atom12, atom12, atom15, atom15, atom15, atom18, atom18, atom20, atom39, atom40, atom41, atom42, atom5, atom5, atom5, atom5, atom5, atom5, atom5, atom7, atom7, atom7, atom7, atom7, atom7, atom9, atom9, atom9, atom9, atom9]) := by decide
  have right_decomp :
      ([atom0, atom0, atom0, atom0, atom0, atom0, atom0, atom2, atom2, atom0, atom4, atom4, atom4, atom1, atom5, atom22, atom7, atom5, atom3, atom7, atom5, atom9, atom24, atom7, atom5, atom9, atom12, atom3, atom7, atom5, atom9, atom12, atom15, atom17, atom7, atom5, atom9, atom12, atom15, atom18, atom4, atom4, atom4, atom2, atom4, atom1, atom2, atom27, atom4, atom1, atom22, atom28, atom28, atom5, atom30, atom7, atom32, atom9, atom34, atom12, atom36, atom15, atom32, atom18, atom20, atom4, atom39, atom40, atom41, atom42] : List Coeffs).Perm
        (([1, 1, 1, 1, 1, 1, 1, 6, 6, 1, 2, 2, 2, 24, 16, 48, 12, 48, 288, 2, 2, 2, 6, 2, 24, 6, -8, 2, 24, 16, 3, 3, -24, -2, -3, -1, -2, 2] : List ℤ).map (fun v => [v]) ++ [atom12, atom12, atom12, atom12, atom15, atom15, atom15, atom18, atom18, atom20, atom39, atom40, atom41, atom42, atom5, atom5, atom5, atom5, atom5, atom5, atom5, atom7, atom7, atom7, atom7, atom7, atom7, atom9, atom9, atom9, atom9, atom9]) := by decide
  change decode (prod [atom0, atom0, atom0, atom0, atom0, atom0, atom0, atom1, atom2, atom0, atom3, atom4, atom3, atom1, atom5, atom3, atom7, atom5, atom3, atom7, atom5, atom9, atom11, atom7, atom5, atom9, atom12, atom14, atom7, atom5, atom9, atom12, atom15, atom17, atom7, atom5, atom9, atom12, atom15, atom18, atom17, atom7, atom5, atom9, atom12, atom15, atom18, atom20, atom44, atom39, atom40, atom41, atom42]) = decode (prod [atom0, atom0, atom0, atom0, atom0, atom0, atom0, atom2, atom2, atom0, atom4, atom4, atom4, atom1, atom5, atom22, atom7, atom5, atom3, atom7, atom5, atom9, atom24, atom7, atom5, atom9, atom12, atom3, atom7, atom5, atom9, atom12, atom15, atom17, atom7, atom5, atom9, atom12, atom15, atom18, atom4, atom4, atom4, atom2, atom4, atom1, atom2, atom27, atom4, atom1, atom22, atom28, atom28, atom5, atom30, atom7, atom32, atom9, atom34, atom12, atom36, atom15, atom32, atom18, atom20, atom4, atom39, atom40, atom41, atom42])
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
  · exact row_16
  · exact row_17
  · exact row_18
  · exact row_19

theorem determinant : (matrix input).det = decode factor :=
  det_of_scaled_LU_algebraic input upper lower factor diagonal r c
    nonzero_diagonal is_lower is_upper (fun i j => entries i j) products

#print axioms determinant

end PaperI.FiniteSlopes.Block9W11
