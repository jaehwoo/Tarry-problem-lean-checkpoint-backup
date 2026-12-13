import PaperILean.FiniteSlopesDetCertificate

namespace PaperI.FiniteSlopes.Block8W14
open DetCertificate

abbrev n : ℕ := 4
noncomputable def input : Table n := table [[[7, 105, 210, 35], [1, 30, 90, 20], [6, 60, 60], [15, 60, 15]],
[[1, 42, 210, 140], [0, 6, 60, 60], [1, 30, 90, 20], [6, 60, 60]],
[[0, 7, 105, 210, 35], [0, 0, 15, 60, 15], [0, 6, 60, 60], [1, 30, 90, 20]],
[[42, 840, 1260], [0, 120, 360], [30, 360, 180], [120, 360]]]
noncomputable def lowerData : List (SparseRow n) := [[(0, [1])],
[(0, [1, 4, 1]), (1, [2])],
[(0, [1, 10, 10]), (2, [2])],
[(0, [1, 30, 138, 1420, 3180, -840, 4600, 1200]), (1, [0, -30, 0, -1440, 1200, -1800]), (2, [6, 54, 432, 1110, -720, 1260]), (3, [24, 72])]]
noncomputable def lower (i : Fin n) : SparseRow n := lowerData.getD i.val []
noncomputable def upper : Table n := table [[[120, 360], [0, 120, 360], [30, 360, 180], [42, 840, 1260]],
[[], [4, 72, 300, 380, 60], [9, 72, 135, 180, -90], [7, 0, -231, -280, -210]],
[[], [], [-5, 0, -240, 200, -300], [-11, -180, -1680, -2800, -2100]],
[[], [], [], [1, 23, 240, 3055, 4850, 18900, 11200, -17500, 21000]]]
noncomputable def diagonal : Fin n → Coeffs := vector [[1], [8, 24], [20, 60], [120, 360, 5760, 12480, -7200, 21600]]
noncomputable def r : List (Fin n × Fin n) := [(0,3), (1,3), (2,3)]
noncomputable def c : List (Fin n × Fin n) := [(0,3)]
noncomputable def factor : Coeffs := [-12, -456, -7380, -88200, -695880, -2214000, -5465700, -8901000, -2268000, 1848000, -6510000, -1260000]

noncomputable def entryCheck (i j : Fin n) : Bool :=
  same (mul (diagonal i) (input (permAction r i) (permAction c j)))
    (sparseDot (lower i) (fun k => upper k j))

end PaperI.FiniteSlopes.Block8W14
