import HNSigned01
import HNSign
import HELU8_14
import HNCase14
namespace PaperII.Finite9.Signed.S14
open PaperII.Finite78.LU
section
open PaperII.Finite78.C8_14
def steps8 : List (Fin 164 × Fin 164) := [(3, 5), (4, 5), (13, 15), (15, 17), (19, 23), (20, 22), (21, 23), (22, 27), (24, 26), (25, 30), (26, 27), (27, 29), (28, 32), (29, 30), (30, 31), (31, 33), (33, 39), (35, 44), (37, 48), (39, 51), (40, 41), (41, 42), (42, 47), (43, 52), (46, 50), (47, 53), (50, 54), (51, 67), (54, 72), (55, 79), (56, 61), (57, 67), (58, 75), (61, 76), (64, 80), (67, 81), (68, 71), (70, 78), (71, 79), (72, 82), (75, 76), (76, 103), (77, 108), (80, 90), (81, 111), (82, 115), (85, 97), (86, 112), (87, 117), (91, 114), (94, 96), (95, 116), (98, 102), (99, 118), (102, 107), (103, 153), (107, 110), (108, 111), (109, 148), (110, 157), (115, 119), (116, 156), (117, 160), (121, 127), (122, 142), (123, 159), (124, 162), (128, 135), (129, 152), (130, 161), (131, 163), (135, 141), (139, 147), (141, 142), (142, 144), (143, 155), (144, 145), (145, 146), (146, 147), (147, 158), (150, 151), (151, 153), (152, 154), (161, 162), (162, 163)]

theorem ordered8 :
    (reduced A : Matrix (Fin 164) (Fin 164) _).det = ((819200*6^990 : ℕ) : ZMod P) := by
  exact signed L U mask piv steps8 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
#print axioms ordered8
end

section
open PaperII.Finite9.C14

theorem ordered9 :
    (reduced A : Matrix (Fin 55) (Fin 55) _).det = ((229043*6^495 : ℕ) : ZMod P) :=
  by
  rw [show A = PaperII.Finite9.C01.A from rfl]
  exact S01.ordered9
#print axioms ordered9
end

end PaperII.Finite9.Signed.S14
