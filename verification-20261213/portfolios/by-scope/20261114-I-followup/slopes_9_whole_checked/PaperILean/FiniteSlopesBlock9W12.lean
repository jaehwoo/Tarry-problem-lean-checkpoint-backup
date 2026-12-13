import PaperILean.FiniteSlopesBlock9W12Rows0
import PaperILean.FiniteSlopesBlock9W12Rows2
import PaperILean.FiniteSlopesBlock9W12Rows4
import PaperILean.FiniteSlopesBlock9W12Rows6
import PaperILean.FiniteSlopesBlock9W12Rows8
import PaperILean.FiniteSlopesBlock9W12Rows10
import PaperILean.FiniteSlopesBlock9W12Rows12
import PaperILean.FiniteSlopesBlock9W12Rows14

namespace PaperI.FiniteSlopes.Block9W12
open DetCertificate

private theorem nonzero_diagonal : same (diagProd diagonal) [] = false := by decide

private noncomputable def atom0 : Coeffs := [1]

private noncomputable def atom1 : Coeffs := [6]

private noncomputable def atom2 : Coeffs := [12]

private noncomputable def atom3 : Coeffs := [2]

private noncomputable def atom4 : Coeffs := [-1, 1]

private noncomputable def atom5 : Coeffs := [-12, 12]

private noncomputable def atom6 : Coeffs := [8]

private noncomputable def atom7 : Coeffs := [-8, 8]

private noncomputable def atom8 : Coeffs := [96]

private noncomputable def atom9 : Coeffs := [-3, 20, 10]

private noncomputable def atom10 : Coeffs := [288, -2208, 960, 960]

private noncomputable def atom11 : Coeffs := [24]

private noncomputable def atom12 : Coeffs := [17, -55, 56, -90, 60]

private noncomputable def atom13 : Coeffs := [1224, -13344, 38472, -46512, 54240, -41280, -7200, 14400]

private noncomputable def atom14 : Coeffs := [4896, -53376, 153888, -186048, 216960, -165120, -28800, 57600]

private noncomputable def atom15 : Coeffs := [240]

private noncomputable def atom16 : Coeffs := [38, -303, 840, -1135, 576, -228, 440, 60]

private noncomputable def atom17 : Coeffs := [465120, -8779440, 65333280, -260226720, 643212000, -1087043760, 1363278240, -1348692480, 944156160, -340329600, 99955200, -49728000, -89280000, 59040000, 8640000]

private noncomputable def atom18 : Coeffs := [48]

private noncomputable def atom19 : Coeffs := [-22, 179, -500, 209, 2066, -4667, 5702, -11065, 17110, -9300, 2700, 900]

private noncomputable def atom20 : Coeffs := [-2046528, 55280832, -648282384, 4381315008, -18854370384, 52501777632, -84392404320, 10781097312, 369993701664, -1294641510240, 2964090753648, -5432233527648, 8302489339440, -10616188777536, 11416795467264, -10222850506560, 7158240571200, -3573462441600, 1198834694400, -113074483200, -341108064000, 340114176000, -137410560000, -259200000, 15292800000, 1555200000]

private noncomputable def atom21 : Coeffs := [36]

private noncomputable def atom22 : Coeffs := [-1, -4, 4]

private noncomputable def atom23 : Coeffs := [1, -5, 6, 6]

private noncomputable def atom24 : Coeffs := [-1, 3, -6, -5, 15]

private noncomputable def atom25 : Coeffs := [1, -9, 30, -45, 75, -150, 50]

private noncomputable def atom26 : Coeffs := [-1534896, 61414272, -1112688972, 11940832044, -81912346056, 341865093600, -465461565660, -4618935351180, 41274365742972, -192510524691612, 615186354967236, -1385522787885228, 1904662123476516, 292127384269980, -10984939295075604, 39803694942448188, -97423047462424284, 186188339967425532, -284741369750704248, 337379508925333632, -262878774505730172, -15191020448296668, 522818859213520848, -1179842141048358960, 1777472315651038320, -2059276695661497600, 1870189733568708000, -1254754197778896000, 473025435274296000, 115403760552240000, -329606746360560000, 286938089507520000, -174391466447520000, 69965129462400000, 50092862400000, -21415044384000000, 12212332416000000, -1678391280000000, -691325280000000, 136468800000000, 20995200000000]

private noncomputable def atom27 : Coeffs := [144]

private noncomputable def atom28 : Coeffs := [1, -2, 6]

private noncomputable def atom29 : Coeffs := [-6139584, 257936256, -4978907568, 58138782480, -449880575904, 2309339111904, -6562663316784, -6547286633040, 190877868205488, -1211091473138544, 4991414395233168, -15083834583877488, 33467303316201552, -47321334359977680, -564885291025872, 254105351352877104, -971760292471097136, 2479426418187852912, -4966625337840404064, 8095969152925181280, -10584344043442491696, 10139374328460661872, -4096286987697067392, -9266503928660722656, 29096279012115525312, -50773096693014912000, 66614308075191732480, -69403175355541190400, 56814688928977344000, -33436689186678912000, 9110953376722944000, 6554296582168320000, -10903632494503680000, 8561506397610240000, -4744915858990080000, 1593102186662400000, 221371913433600000, -618373289664000000, 303757807104000000, -34204913280000000, -17599576320000000, 3107289600000000, 503884800000000]

private noncomputable def atom30 : Coeffs := [3]

private noncomputable def atom31 : Coeffs := [4]

private noncomputable def atom32 : Coeffs := [12, -92, 40, 40]

private noncomputable def atom33 : Coeffs := [32]

private noncomputable def atom34 : Coeffs := [96, -736, 320, 320]

private noncomputable def atom35 : Coeffs := [16]

private noncomputable def atom36 : Coeffs := [816, -8896, 25648, -31008, 36160, -27520, -4800, 9600]

private noncomputable def atom37 : Coeffs := [31008, -585296, 4355552, -17348448, 42880800, -72469584, 90885216, -89912832, 62943744, -22688640, 6663680, -3315200, -5952000, 3936000, 576000]

private noncomputable def atom38 : Coeffs := [255816, -11258976, 231507330, -2961203898, 26422902588, -174513941544, 881324304138, -3453530424198, 10460357956182, -23570466072918, 33592236955194, 2269652535090, -192153349565670, 729004111024710, -1853806626515586, 3697293793086486, -5967227101337574, 7626693583125318, -6918787779400860, 1952007295882440, 8329948783155162, -22979929207708110, 38103035427866280, -47691501700904400, 46932762573243000, -35284274486340000, 17169859310214000, -690835556400000, -7394793079260000, 7581869999400000, -4972194587880000, 2393243431200000, -396507668400000, -501850512000000, 413022564000000, -90318240000000, -22025520000000, 6561000000000, 874800000000]

private noncomputable def atom39 : Coeffs := [-511632, 20471424, -370896324, 3980277348, -27304115352, 113955031200, -155153855220, -1539645117060, 13758121914324, -64170174897204, 205062118322412, -461840929295076, 634887374492172, 97375794756660, -3661646431691868, 13267898314149396, -32474349154141428, 62062779989141844, -94913789916901416, 112459836308444544, -87626258168576724, -5063673482765556, 174272953071173616, -393280713682786320, 592490771883679440, -686425565220499200, 623396577856236000, -418251399259632000, 157675145091432000, 38467920184080000, -109868915453520000, 95646029835840000, -58130488815840000, 23321709820800000, 16697620800000, -7138348128000000, 4070777472000000, -559463760000000, -230441760000000, 45489600000000, 6998400000000]

private noncomputable def atom40 : Coeffs := [-12]

private noncomputable def atom41 : Coeffs := [-6, 6]

private noncomputable def atom42 : Coeffs := [-6]

private noncomputable def atom43 : Coeffs := [-18, 138, -60, -60]

private noncomputable def atom44 : Coeffs := [20]

private noncomputable def atom45 : Coeffs := [340, -1100, 1120, -1800, 1200]

private noncomputable def atom46 : Coeffs := [-34, -26, 464, -708, 1048, -1200, 480]

private noncomputable def atom47 : Coeffs := [-3]

private noncomputable def atom48 : Coeffs := [-114, 909, -2520, 3405, -1728, 684, -1320, -180]

private noncomputable def atom49 : Coeffs := [66, -537, 1500, -627, -6198, 14001, -17106, 33195, -51330, 27900, -8100, -2700]

private noncomputable def atom50 : Coeffs := [1, -1, 2]

private noncomputable def atom51 : Coeffs := [3, -54, 444, -2184, 7137, -16266, 26397, -29934, 16116, 33000, -116685, 168150, -132600, 10800, 76500, -27000]

private noncomputable def atom52 : Coeffs := [1, 6, 2]

private noncomputable def atom53 : Coeffs := [2, 8, -8, 64, 24]

private noncomputable def atom54 : Coeffs := [-1]

private noncomputable def atom55 : Coeffs := [1, 6]

private noncomputable def atom56 : Coeffs := [1, -2, 40, -60, 60]

private noncomputable def atom57 : Coeffs := [-1, -4, -28, -180, 300, -360]

private noncomputable def atom58 : Coeffs := [1728]

private noncomputable def atom59 : Coeffs := [-1728, 13824, -38016, -235008, 4287168, -26984448, 54250560, 282804480, -2494385280, 9457136640, -22823128512, 38735601408, -47384873856, 29539261440, 44187655680, -163464376320, 255178598400, -205236633600, 24831360000, 105878016000, -90014976000, -7464960000, 11197440000]

private theorem factors_atom5 :
    decode atom5 = decode (prod [atom2, atom4]) :=
  same_sound (show same atom5 (prod [atom2, atom4]) = true from rfl)

private theorem factors_atom7 :
    decode atom7 = decode (prod [atom6, atom4]) :=
  same_sound (show same atom7 (prod [atom6, atom4]) = true from rfl)

private theorem factors_atom10 :
    decode atom10 = decode (prod [atom8, atom4, atom9]) :=
  same_sound (show same atom10 (prod [atom8, atom4, atom9]) = true from rfl)

private theorem factors_atom13 :
    decode atom13 = decode (prod [atom11, atom4, atom9, atom12]) :=
  same_sound (show same atom13 (prod [atom11, atom4, atom9, atom12]) = true from rfl)

private theorem factors_atom14 :
    decode atom14 = decode (prod [atom8, atom4, atom9, atom12]) :=
  same_sound (show same atom14 (prod [atom8, atom4, atom9, atom12]) = true from rfl)

private theorem factors_atom17 :
    decode atom17 = decode (prod [atom15, atom4, atom9, atom12, atom16]) :=
  same_sound (show same atom17 (prod [atom15, atom4, atom9, atom12, atom16]) = true from rfl)

private theorem factors_atom20 :
    decode atom20 = decode (prod [atom18, atom4, atom9, atom12, atom16, atom19]) :=
  same_sound (show same atom20 (prod [atom18, atom4, atom9, atom12, atom16, atom19]) = true from rfl)

private theorem factors_atom26 :
    decode atom26 = decode (prod [atom21, atom4, atom22, atom9, atom23, atom24, atom12, atom25, atom16, atom19]) :=
  same_sound (show same atom26 (prod [atom21, atom4, atom22, atom9, atom23, atom24, atom12, atom25, atom16, atom19]) = true from rfl)

private theorem factors_atom29 :
    decode atom29 = decode (prod [atom27, atom4, atom22, atom28, atom9, atom23, atom24, atom12, atom25, atom16, atom19]) :=
  same_sound (show same atom29 (prod [atom27, atom4, atom22, atom28, atom9, atom23, atom24, atom12, atom25, atom16, atom19]) = true from rfl)

private theorem factors_atom32 :
    decode atom32 = decode (prod [atom31, atom4, atom9]) :=
  same_sound (show same atom32 (prod [atom31, atom4, atom9]) = true from rfl)

private theorem factors_atom34 :
    decode atom34 = decode (prod [atom33, atom4, atom9]) :=
  same_sound (show same atom34 (prod [atom33, atom4, atom9]) = true from rfl)

private theorem factors_atom36 :
    decode atom36 = decode (prod [atom35, atom4, atom9, atom12]) :=
  same_sound (show same atom36 (prod [atom35, atom4, atom9, atom12]) = true from rfl)

private theorem factors_atom37 :
    decode atom37 = decode (prod [atom35, atom4, atom9, atom12, atom16]) :=
  same_sound (show same atom37 (prod [atom35, atom4, atom9, atom12, atom16]) = true from rfl)

private theorem factors_atom38 :
    decode atom38 = decode (prod [atom1, atom4, atom9, atom23, atom24, atom12, atom25, atom16, atom19]) :=
  same_sound (show same atom38 (prod [atom1, atom4, atom9, atom23, atom24, atom12, atom25, atom16, atom19]) = true from rfl)

private theorem factors_atom39 :
    decode atom39 = decode (prod [atom2, atom4, atom22, atom9, atom23, atom24, atom12, atom25, atom16, atom19]) :=
  same_sound (show same atom39 (prod [atom2, atom4, atom22, atom9, atom23, atom24, atom12, atom25, atom16, atom19]) = true from rfl)

private theorem factors_atom41 :
    decode atom41 = decode (prod [atom1, atom4]) :=
  same_sound (show same atom41 (prod [atom1, atom4]) = true from rfl)

private theorem factors_atom43 :
    decode atom43 = decode (prod [atom42, atom4, atom9]) :=
  same_sound (show same atom43 (prod [atom42, atom4, atom9]) = true from rfl)

private theorem factors_atom45 :
    decode atom45 = decode (prod [atom44, atom12]) :=
  same_sound (show same atom45 (prod [atom44, atom12]) = true from rfl)

private theorem factors_atom46 :
    decode atom46 = decode (prod [atom3, atom22, atom12]) :=
  same_sound (show same atom46 (prod [atom3, atom22, atom12]) = true from rfl)

private theorem factors_atom48 :
    decode atom48 = decode (prod [atom47, atom16]) :=
  same_sound (show same atom48 (prod [atom47, atom16]) = true from rfl)

private theorem factors_atom49 :
    decode atom49 = decode (prod [atom47, atom19]) :=
  same_sound (show same atom49 (prod [atom47, atom19]) = true from rfl)

private theorem factors_atom51 :
    decode atom51 = decode (prod [atom47, atom50, atom23, atom24, atom25]) :=
  same_sound (show same atom51 (prod [atom47, atom50, atom23, atom24, atom25]) = true from rfl)

private theorem factors_atom53 :
    decode atom53 = decode (prod [atom3, atom52, atom28]) :=
  same_sound (show same atom53 (prod [atom3, atom52, atom28]) = true from rfl)

private theorem factors_atom57 :
    decode atom57 = decode (prod [atom54, atom55, atom56]) :=
  same_sound (show same atom57 (prod [atom54, atom55, atom56]) = true from rfl)

private theorem factors_atom59 :
    decode atom59 = decode (prod [atom58, atom55, atom50, atom52, atom23, atom24, atom56, atom25]) :=
  same_sound (show same atom59 (prod [atom58, atom55, atom50, atom52, atom23, atom24, atom56, atom25]) = true from rfl)

private theorem diagonal_d :
    decode (diagProd diagonal) = decode (prod [atom0, atom0, atom0, atom1, atom0, atom2, atom3, atom2, atom4, atom6, atom4, atom8, atom4, atom9, atom11, atom4, atom9, atom12, atom8, atom4, atom9, atom12, atom15, atom4, atom9, atom12, atom16, atom18, atom4, atom9, atom12, atom16, atom19, atom21, atom4, atom22, atom9, atom23, atom24, atom12, atom25, atom16, atom19, atom27, atom4, atom22, atom28, atom9, atom23, atom24, atom12, atom25, atom16, atom19]) := by
  rw [decode_diagProd_eq_of_checked_factors _ [atom0, atom0, atom0, atom1, atom0, atom2, atom3, atom5, atom7, atom10, atom13, atom14, atom17, atom20, atom26, atom29] (by rfl)]
  simp only [prod_cons, factors_atom5, factors_atom7, factors_atom10, factors_atom13, factors_atom14, factors_atom17, factors_atom20, factors_atom26, factors_atom29, prod_nil, mul_assoc, mul_one]

private theorem diagonal_l :
    decode (diagProd (fun i => sparseEntry (lower i) i)) = decode (prod [atom0, atom0, atom0, atom3, atom0, atom3, atom3, atom30, atom3, atom31, atom31, atom4, atom9, atom33, atom4, atom9, atom35, atom4, atom9, atom12, atom35, atom4, atom9, atom12, atom16, atom1, atom4, atom9, atom23, atom24, atom12, atom25, atom16, atom19, atom2, atom4, atom22, atom9, atom23, atom24, atom12, atom25, atom16, atom19]) := by
  rw [decode_diagProd_eq_of_checked_factors _ [atom0, atom0, atom0, atom3, atom0, atom3, atom3, atom30, atom3, atom31, atom32, atom34, atom36, atom37, atom38, atom39] (by rfl)]
  simp only [prod_cons, factors_atom32, factors_atom34, factors_atom36, factors_atom37, factors_atom38, factors_atom39, prod_nil, mul_assoc, mul_one]

private theorem diagonal_u :
    decode (diagProd (fun i => upper i i)) = decode (prod [atom1, atom1, atom1, atom40, atom11, atom2, atom2, atom4, atom1, atom4, atom42, atom4, atom9, atom44, atom12, atom3, atom22, atom12, atom47, atom16, atom47, atom19, atom47, atom50, atom23, atom24, atom25, atom3, atom52, atom28, atom54, atom55, atom56]) := by
  rw [decode_diagProd_eq_of_checked_factors _ [atom1, atom1, atom1, atom40, atom11, atom2, atom5, atom41, atom43, atom45, atom46, atom48, atom49, atom51, atom53, atom57] (by rfl)]
  simp only [prod_cons, factors_atom5, factors_atom41, factors_atom43, factors_atom45, factors_atom46, factors_atom48, factors_atom49, factors_atom51, factors_atom53, factors_atom57, prod_nil, mul_assoc, mul_one]

private theorem signedFactor_correct :
    decode atom59 = Polynomial.C (swapSign r * swapSign c) * decode factor := by
  rw [← decode_scale]
  exact same_sound (by rfl)

private theorem products : decode (diagProd diagonal) * Polynomial.C (swapSign r * swapSign c) *
      decode factor = decode (diagProd (fun i => sparseEntry (lower i) i)) *
        decode (diagProd (fun i => upper i i)) := by
  rw [mul_assoc, ← signedFactor_correct, diagonal_d, diagonal_l, diagonal_u, factors_atom59]
  rw [← prod_decode_append, ← prod_decode_append]
  have left_decomp :
      ([atom0, atom0, atom0, atom1, atom0, atom2, atom3, atom2, atom4, atom6, atom4, atom8, atom4, atom9, atom11, atom4, atom9, atom12, atom8, atom4, atom9, atom12, atom15, atom4, atom9, atom12, atom16, atom18, atom4, atom9, atom12, atom16, atom19, atom21, atom4, atom22, atom9, atom23, atom24, atom12, atom25, atom16, atom19, atom27, atom4, atom22, atom28, atom9, atom23, atom24, atom12, atom25, atom16, atom19, atom58, atom55, atom50, atom52, atom23, atom24, atom56, atom25] : List Coeffs).Perm
        (([1, 1, 1, 6, 1, 12, 2, 12, 8, 96, 24, 96, 240, 48, 36, 144, 1728] : List ℤ).map (fun v => [v]) ++ [atom12, atom12, atom12, atom12, atom12, atom12, atom16, atom16, atom16, atom16, atom19, atom19, atom19, atom22, atom22, atom23, atom23, atom23, atom24, atom24, atom24, atom25, atom25, atom25, atom28, atom4, atom4, atom4, atom4, atom4, atom4, atom4, atom4, atom4, atom50, atom52, atom55, atom56, atom9, atom9, atom9, atom9, atom9, atom9, atom9]) := by decide
  have right_decomp :
      ([atom0, atom0, atom0, atom3, atom0, atom3, atom3, atom30, atom3, atom31, atom31, atom4, atom9, atom33, atom4, atom9, atom35, atom4, atom9, atom12, atom35, atom4, atom9, atom12, atom16, atom1, atom4, atom9, atom23, atom24, atom12, atom25, atom16, atom19, atom2, atom4, atom22, atom9, atom23, atom24, atom12, atom25, atom16, atom19, atom1, atom1, atom1, atom40, atom11, atom2, atom2, atom4, atom1, atom4, atom42, atom4, atom9, atom44, atom12, atom3, atom22, atom12, atom47, atom16, atom47, atom19, atom47, atom50, atom23, atom24, atom25, atom3, atom52, atom28, atom54, atom55, atom56] : List Coeffs).Perm
        (([1, 1, 1, 2, 1, 2, 2, 3, 2, 4, 4, 32, 16, 16, 6, 12, 6, 6, 6, -12, 24, 12, 12, 6, -6, 20, 2, -3, -3, -3, 2, -1] : List ℤ).map (fun v => [v]) ++ [atom12, atom12, atom12, atom12, atom12, atom12, atom16, atom16, atom16, atom16, atom19, atom19, atom19, atom22, atom22, atom23, atom23, atom23, atom24, atom24, atom24, atom25, atom25, atom25, atom28, atom4, atom4, atom4, atom4, atom4, atom4, atom4, atom4, atom4, atom50, atom52, atom55, atom56, atom9, atom9, atom9, atom9, atom9, atom9, atom9]) := by decide
  change decode (prod [atom0, atom0, atom0, atom1, atom0, atom2, atom3, atom2, atom4, atom6, atom4, atom8, atom4, atom9, atom11, atom4, atom9, atom12, atom8, atom4, atom9, atom12, atom15, atom4, atom9, atom12, atom16, atom18, atom4, atom9, atom12, atom16, atom19, atom21, atom4, atom22, atom9, atom23, atom24, atom12, atom25, atom16, atom19, atom27, atom4, atom22, atom28, atom9, atom23, atom24, atom12, atom25, atom16, atom19, atom58, atom55, atom50, atom52, atom23, atom24, atom56, atom25]) = decode (prod [atom0, atom0, atom0, atom3, atom0, atom3, atom3, atom30, atom3, atom31, atom31, atom4, atom9, atom33, atom4, atom9, atom35, atom4, atom9, atom12, atom35, atom4, atom9, atom12, atom16, atom1, atom4, atom9, atom23, atom24, atom12, atom25, atom16, atom19, atom2, atom4, atom22, atom9, atom23, atom24, atom12, atom25, atom16, atom19, atom1, atom1, atom1, atom40, atom11, atom2, atom2, atom4, atom1, atom4, atom42, atom4, atom9, atom44, atom12, atom3, atom22, atom12, atom47, atom16, atom47, atom19, atom47, atom50, atom23, atom24, atom25, atom3, atom52, atom28, atom54, atom55, atom56])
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

end PaperI.FiniteSlopes.Block9W12
