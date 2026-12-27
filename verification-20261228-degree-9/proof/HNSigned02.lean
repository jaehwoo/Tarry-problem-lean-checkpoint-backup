import HNSign
import HELU8_02
import HNCase02
namespace PaperII.Finite9.Signed.S02
open PaperII.Finite78.LU
section
open PaperII.Finite78.C8_02
def steps8 : List (Fin 164 × Fin 164) := [(7, 9), (9, 10), (13, 19), (15, 20), (17, 21), (20, 34), (23, 35), (24, 25), (25, 26), (26, 36), (28, 30), (30, 55), (34, 56), (36, 37), (37, 38), (38, 57), (40, 44), (41, 42), (42, 83), (44, 48), (45, 46), (46, 84), (48, 51), (50, 85), (51, 52), (52, 53), (53, 57), (54, 58), (55, 119), (60, 120), (64, 65), (65, 121), (67, 72), (69, 70), (70, 86), (72, 76), (75, 87), (76, 77), (77, 79), (80, 88), (84, 85), (85, 87), (86, 122), (87, 88), (88, 89), (89, 90), (91, 93), (92, 123), (93, 103), (94, 97), (95, 108), (98, 124), (99, 111), (100, 115), (102, 107), (105, 112), (106, 117), (111, 116), (112, 118), (118, 119), (119, 153), (122, 125), (123, 128), (124, 126), (125, 148), (126, 157), (130, 133), (131, 142), (132, 156), (133, 160), (138, 161), (139, 141), (141, 152), (144, 162), (145, 147), (147, 158), (150, 163), (151, 155), (152, 154), (153, 159), (157, 163), (160, 161), (161, 162), (162, 163)]

theorem ordered8 :
    (reduced A : Matrix (Fin 164) (Fin 164) _).det = ((133186*6^990 : ℕ) : ZMod P) := by
  exact signed L U mask piv steps8 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
#print axioms ordered8
end

section
open PaperII.Finite9.C02
def steps9 : List (Fin 55 × Fin 55) := [(7, 10), (9, 11), (11, 12), (15, 18), (17, 26), (20, 33), (22, 24), (23, 39), (26, 44), (27, 32), (28, 33), (29, 48), (31, 38), (32, 51), (33, 34), (34, 43), (35, 53), (37, 47), (38, 51), (39, 54), (42, 50), (44, 45), (45, 52), (51, 52), (52, 54)]

theorem ordered9 :
    (reduced A : Matrix (Fin 55) (Fin 55) _).det = ((522586*6^495 : ℕ) : ZMod P) := by
  exact signed L U mask piv steps9 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
#print axioms ordered9
end

end PaperII.Finite9.Signed.S02
