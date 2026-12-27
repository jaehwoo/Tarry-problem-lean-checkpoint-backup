import HNSign
import HELU8_09
import HNCase09
namespace PaperII.Finite9.Signed.S09
open PaperII.Finite78.LU
section
open PaperII.Finite78.C8_09
def steps8 : List (Fin 164 × Fin 164) := [(3, 5), (13, 15), (16, 17), (19, 22), (20, 23), (21, 26), (22, 30), (23, 27), (24, 29), (25, 26), (26, 27), (27, 30), (28, 31), (29, 30), (31, 32), (32, 33), (37, 38), (39, 40), (40, 44), (41, 43), (42, 44), (43, 44), (45, 48), (46, 47), (47, 49), (48, 49), (50, 51), (55, 59), (56, 61), (57, 67), (58, 66), (59, 60), (60, 65), (61, 71), (62, 63), (63, 72), (64, 67), (65, 70), (66, 70), (67, 75), (68, 79), (70, 76), (74, 78), (75, 81), (77, 80), (80, 82), (81, 83), (82, 103), (84, 108), (85, 87), (88, 111), (89, 90), (93, 94), (96, 112), (98, 101), (99, 102), (102, 103), (104, 115), (105, 107), (107, 109), (108, 109), (109, 110), (110, 111), (112, 117), (115, 127), (119, 124), (120, 125), (121, 126), (122, 127), (124, 135), (125, 127), (126, 134), (127, 128), (129, 135), (130, 142), (131, 148), (132, 152), (134, 147), (135, 136), (136, 141), (140, 153), (141, 156), (142, 157), (144, 155), (146, 151), (150, 160), (151, 158), (152, 159), (154, 161), (156, 162), (157, 158), (159, 163)]

theorem ordered8 :
    (reduced A : Matrix (Fin 164) (Fin 164) _).det = ((42270*6^990 : ℕ) : ZMod P) := by
  exact signed L U mask piv steps8 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
#print axioms ordered8
end

section
open PaperII.Finite9.C09
def steps9 : List (Fin 55 × Fin 55) := [(4, 10), (5, 11), (6, 12), (7, 13), (9, 19), (11, 20), (13, 21), (15, 22), (17, 27), (19, 28), (21, 29), (23, 30), (26, 34), (29, 35), (32, 36), (35, 37), (38, 40), (45, 46), (46, 48), (47, 50)]

theorem ordered9 :
    (reduced A : Matrix (Fin 55) (Fin 55) _).det = ((312469*6^495 : ℕ) : ZMod P) := by
  exact signed L U mask piv steps9 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
#print axioms ordered9
end

end PaperII.Finite9.Signed.S09
