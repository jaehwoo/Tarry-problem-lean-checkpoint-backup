import HNSign
import HELU8_20
import HNCase20
namespace PaperII.Finite9.Signed.S20
open PaperII.Finite78.LU
section
open PaperII.Finite78.C8_20
def steps8 : List (Fin 164 × Fin 164) := [(1, 3), (2, 9), (3, 19), (4, 34), (5, 55), (6, 83), (7, 119), (11, 20), (12, 35), (13, 56), (14, 84), (15, 120), (19, 21), (20, 36), (21, 57), (22, 85), (23, 121), (24, 57), (26, 34), (27, 83), (29, 56), (31, 57), (32, 37), (33, 40), (34, 58), (35, 62), (36, 86), (37, 91), (38, 122), (39, 128), (50, 59), (51, 63), (52, 87), (53, 92), (54, 123), (55, 129), (68, 88), (69, 93), (70, 124), (71, 130), (72, 129), (73, 119), (75, 86), (76, 84), (86, 88), (87, 89), (88, 94), (89, 98), (90, 125), (91, 131), (92, 136), (111, 126), (112, 132), (113, 137), (122, 127), (125, 133), (128, 134), (129, 135), (130, 138), (131, 139), (132, 140), (133, 141), (134, 143), (137, 142), (138, 144), (141, 145), (142, 146), (145, 147), (146, 148), (147, 149), (148, 150), (149, 151), (150, 152), (151, 154), (153, 155), (161, 162)]

theorem ordered8 :
    (reduced A : Matrix (Fin 164) (Fin 164) _).det = ((116464*6^990 : ℕ) : ZMod P) := by
  exact signed L U mask piv steps8 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
#print axioms ordered8
end

section
open PaperII.Finite9.C20
def steps9 : List (Fin 55 × Fin 55) := [(4, 10), (6, 11), (8, 12), (10, 13), (11, 19), (13, 14), (14, 20), (17, 21), (20, 22), (21, 27), (23, 24), (25, 28), (27, 28), (30, 33), (31, 32), (35, 39), (36, 38), (40, 44), (41, 43), (45, 48), (46, 47), (49, 51), (52, 53)]

theorem ordered9 :
    (reduced A : Matrix (Fin 55) (Fin 55) _).det = ((185553*6^495 : ℕ) : ZMod P) := by
  exact signed L U mask piv steps9 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
#print axioms ordered9
end

end PaperII.Finite9.Signed.S20
