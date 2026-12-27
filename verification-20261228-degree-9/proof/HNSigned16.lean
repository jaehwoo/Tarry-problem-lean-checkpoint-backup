import HNSign
import HELU8_16
import HNCase16
namespace PaperII.Finite9.Signed.S16
open PaperII.Finite78.LU
section
open PaperII.Finite78.C8_16
def steps8 : List (Fin 164 × Fin 164) := [(4, 5), (6, 7), (10, 11), (14, 15), (15, 16), (18, 19), (21, 22), (22, 23), (23, 27), (25, 26), (26, 30), (27, 31), (30, 34), (31, 32), (32, 33), (33, 34), (34, 35), (35, 39), (37, 38), (38, 44), (39, 47), (40, 41), (41, 51), (42, 47), (44, 55), (45, 48), (47, 53), (50, 56), (51, 52), (53, 54), (55, 56), (56, 57), (57, 61), (59, 72), (62, 83), (63, 67), (65, 76), (67, 68), (68, 84), (69, 75), (71, 79), (72, 73), (73, 74), (74, 85), (75, 80), (76, 77), (80, 81), (82, 86), (83, 119), (84, 86), (85, 90), (87, 103), (89, 108), (90, 95), (91, 96), (92, 120), (93, 112), (94, 97), (96, 111), (97, 98), (98, 115), (99, 100), (100, 101), (101, 121), (102, 116), (103, 107), (105, 114), (107, 119), (109, 122), (110, 117), (115, 118), (117, 123), (118, 148), (119, 123), (121, 142), (123, 153), (126, 156), (128, 160), (132, 135), (134, 152), (136, 157), (137, 140), (138, 162), (140, 141), (142, 147), (144, 158), (146, 161), (147, 150), (148, 163), (150, 151), (152, 155), (153, 154), (154, 159)]

theorem ordered8 :
    (reduced A : Matrix (Fin 164) (Fin 164) _).det = ((683387*6^990 : ℕ) : ZMod P) := by
  exact signed L U mask piv steps8 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
#print axioms ordered8
end

section
open PaperII.Finite9.C16
def steps9 : List (Fin 55 × Fin 55) := [(11, 12), (20, 26), (24, 25), (28, 32), (29, 33), (31, 38), (32, 39), (34, 43), (35, 44), (38, 48), (39, 40), (41, 51), (43, 45), (44, 53)]

theorem ordered9 :
    (reduced A : Matrix (Fin 55) (Fin 55) _).det = ((522586*6^495 : ℕ) : ZMod P) := by
  exact signed L U mask piv steps9 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
#print axioms ordered9
end

end PaperII.Finite9.Signed.S16
