import HNSign
import HELU8_22
import HNCase22
namespace PaperII.Finite9.Signed.S22
open PaperII.Finite78.LU
section
open PaperII.Finite78.C8_22
def steps8 : List (Fin 164 × Fin 164) := [(3, 5), (4, 5), (10, 11), (11, 12), (13, 15), (14, 16), (16, 17), (17, 18), (19, 23), (20, 27), (21, 22), (22, 23), (23, 30), (24, 26), (26, 32), (27, 29), (29, 33), (30, 31), (32, 39), (35, 44), (37, 38), (38, 48), (39, 41), (40, 43), (41, 51), (43, 47), (44, 52), (45, 49), (46, 50), (47, 53), (48, 51), (49, 55), (50, 54), (51, 52), (53, 72), (55, 56), (56, 76), (57, 67), (59, 79), (62, 80), (63, 75), (65, 81), (68, 82), (69, 78), (73, 83), (74, 108), (75, 103), (79, 84), (80, 115), (81, 111), (84, 85), (85, 87), (86, 117), (87, 112), (88, 89), (89, 97), (91, 92), (92, 114), (93, 95), (95, 107), (96, 115), (97, 119), (98, 116), (99, 100), (101, 113), (103, 120), (104, 118), (107, 142), (109, 121), (110, 153), (111, 127), (113, 148), (115, 122), (116, 157), (117, 152), (118, 121), (119, 120), (120, 160), (121, 135), (125, 161), (126, 156), (129, 162), (130, 147), (134, 163), (135, 159), (136, 140), (138, 155), (140, 141), (141, 142), (142, 145), (144, 158), (145, 146), (146, 147), (147, 148), (148, 151), (151, 152), (152, 154), (154, 155), (155, 156), (157, 163), (160, 162), (162, 163)]

theorem ordered8 :
    (reduced A : Matrix (Fin 164) (Fin 164) _).det = ((488863*6^990 : ℕ) : ZMod P) := by
  exact signed L U mask piv steps8 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
#print axioms ordered8
end

section
open PaperII.Finite9.C22
def steps9 : List (Fin 55 × Fin 55) := [(5, 10), (7, 11), (9, 12), (11, 13), (13, 14), (14, 19), (17, 20), (20, 21), (21, 26), (22, 24), (24, 33), (28, 39), (29, 32), (30, 31), (32, 44), (33, 38), (34, 37), (35, 36), (36, 48), (37, 43), (40, 51), (41, 47), (45, 53), (46, 50), (47, 49), (48, 49), (50, 54), (51, 52), (52, 54)]

theorem ordered9 :
    (reduced A : Matrix (Fin 55) (Fin 55) _).det = ((40713*6^495 : ℕ) : ZMod P) := by
  exact signed L U mask piv steps9 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
#print axioms ordered9
end

end PaperII.Finite9.Signed.S22
