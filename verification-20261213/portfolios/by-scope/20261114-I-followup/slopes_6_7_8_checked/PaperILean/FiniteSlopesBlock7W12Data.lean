import PaperILean.FiniteSlopesDetCertificate

namespace PaperI.FiniteSlopes.Block7W12
open DetCertificate

abbrev n : ℕ := 4
noncomputable def input : Table n := table [[[6, 60, 60], [1, 20, 30], [5, 30, 10], [10, 20]],
[[1, 30, 90, 20], [0, 5, 30, 10], [1, 20, 30], [5, 30, 10]],
[[0, 6, 60, 60], [0, 0, 10, 20], [0, 5, 30, 10], [1, 20, 30]],
[[30, 360, 180], [0, 60, 60], [20, 120], [60, 60]]]
noncomputable def lowerData : List (SparseRow n) := [[(0, [1])],
[(0, [6, 6]), (1, [1])],
[(0, [-1, -16, 80, 720, 900]), (1, [-1, -20, -120, -200, -100]), (2, [5, 10])],
[(0, [-3, -114, -1230, -720, 66624, 448800, 1208640, 1506240, 1105200, 554400, 108000]), (1, [-2, -88, -1422, -11696, -55240, -148800, -211760, -193600, -124800, -48000, -12000]), (2, [11, 248, 1742, 5980, 8500, 5200, 4200, 1200]), (3, [-2, -16, 96, 920, 1960, 1200])]]
noncomputable def lower (i : Fin n) : SparseRow n := lowerData.getD i.val []
noncomputable def upper : Table n := table [[[10, 20], [6, 60, 60], [5, 30, 10], [1, 20, 30]],
[[], [-6, 24, 180], [-10, -50, 0, -60], [-6, -66, -120, -60]],
[[], [], [-1, -36, -390, -1520, -1860, -1200, -600], [-1, -28, -342, -2000, -4580, -3600, -600]],
[[], [], [], [-1, -12, -86, -860, 420, -2800, 600, 1200]]]
noncomputable def diagonal : Fin n → Coeffs := vector [[1], [1, 2], [-10, 20, 380, 600], [-6, -204, -1680, 4128, 108960, 502080, 982080, 950400, 568800, 216000]]
noncomputable def r : List (Fin n × Fin n) := [(1,3)]
noncomputable def c : List (Fin n × Fin n) := [(0,3), (1,3)]
noncomputable def factor : Coeffs := [-10, -220, -2160, -18400, -90400, -72000, -232000, -208000, 180000, 120000]

noncomputable def entryCheck (i j : Fin n) : Bool :=
  same (mul (diagonal i) (input (permAction r i) (permAction c j)))
    (sparseDot (lower i) (fun k => upper k j))

end PaperI.FiniteSlopes.Block7W12
