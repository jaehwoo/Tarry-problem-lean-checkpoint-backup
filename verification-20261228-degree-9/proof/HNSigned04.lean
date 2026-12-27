import HNSign
import HELU8_04
import HNCase04
namespace PaperII.Finite9.Signed.S04
open PaperII.Finite78.LU
section
open PaperII.Finite78.C8_04
def steps8 : List (Fin 164 × Fin 164) := [(4, 5), (6, 7), (13, 15), (15, 17), (17, 18), (19, 22), (20, 23), (21, 22), (22, 26), (23, 30), (25, 27), (26, 32), (28, 31), (29, 33), (31, 33), (32, 33), (33, 39), (35, 44), (38, 47), (39, 51), (41, 42), (42, 48), (43, 53), (44, 45), (46, 52), (47, 54), (48, 49), (49, 50), (50, 51), (51, 67), (53, 72), (56, 57), (57, 75), (58, 79), (62, 76), (63, 81), (67, 80), (68, 82), (70, 71), (71, 78), (74, 103), (77, 108), (79, 83), (81, 89), (82, 111), (83, 115), (86, 90), (87, 95), (88, 112), (89, 117), (92, 96), (93, 97), (94, 116), (95, 118), (98, 101), (99, 114), (103, 148), (106, 107), (107, 153), (112, 119), (113, 156), (114, 160), (117, 120), (118, 127), (119, 135), (120, 157), (121, 162), (125, 141), (126, 142), (127, 161), (128, 163), (131, 146), (132, 157), (133, 159), (136, 137), (137, 147), (141, 152), (145, 155), (146, 151), (150, 158), (152, 154), (155, 156), (157, 163), (160, 161), (161, 162), (162, 163)]

theorem ordered8 :
    (reduced A : Matrix (Fin 164) (Fin 164) _).det = ((833545*6^990 : ℕ) : ZMod P) := by
  exact signed L U mask piv steps8 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
#print axioms ordered8
end

section
open PaperII.Finite9.C04
def steps9 : List (Fin 55 × Fin 55) := [(6, 10), (7, 11), (8, 12), (12, 13), (13, 14), (14, 15), (16, 19), (17, 18), (18, 20), (19, 26), (20, 21), (22, 23), (23, 25), (24, 33), (26, 39), (27, 29), (28, 44), (29, 30), (30, 32), (31, 32), (32, 38), (34, 43), (35, 36), (36, 48), (38, 51), (40, 53), (41, 42), (42, 47), (43, 44), (44, 50), (46, 52), (48, 54), (51, 52)]

theorem ordered9 :
    (reduced A : Matrix (Fin 55) (Fin 55) _).det = ((814480*6^495 : ℕ) : ZMod P) := by
  exact signed L U mask piv steps9 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
#print axioms ordered9
end

end PaperII.Finite9.Signed.S04
