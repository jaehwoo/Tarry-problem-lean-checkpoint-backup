import PaperILean.FiniteSlopesDetCertificate

namespace PaperI.FiniteSlopes.Block6W10
open DetCertificate

abbrev n : ℕ := 4
noncomputable def input : Table n := table [[[5, 30, 10], [1, 12, 6], [4, 12], [6, 4]],
[[1, 20, 30], [0, 4, 12], [1, 12, 6], [4, 12]],
[[0, 5, 30, 10], [0, 0, 6, 4], [0, 4, 12], [1, 12, 6]],
[[20, 120], [0, 24], [12, 24], [24]]]
noncomputable def lowerData : List (SparseRow n) := [[(0, [1])],
[(0, [1, 3]), (1, [2])],
[(0, [3, -4, 14, 12]), (1, [-4, -16, 16]), (2, [4])],
[(0, [1, 10, -12, 60, 36]), (1, [4, 24, 24, 48]), (2, [0, -8]), (3, [8])]]
noncomputable def lower (i : Fin n) : SparseRow n := lowerData.getD i.val []
noncomputable def upper : Table n := table [[[24], [12, 24], [0, 24], [20, 120]],
[[], [-3, 6, -18], [], [-7, -30, -90]],
[[], [], [3, 12, -12, 96, 36], [-7, -68, -192, -240, 180]],
[[], [], [], [1, 4, 28, 180, -300, 360]]]
noncomputable def diagonal : Fin n → Coeffs := vector [[1], [6], [12, -24, 72], [24, -48, 144]]
noncomputable def r : List (Fin n × Fin n) := [(0,3), (2,3)]
noncomputable def c : List (Fin n × Fin n) := [(0,3), (1,2)]
noncomputable def factor : Coeffs := [-8, -80, -432, -2848, -6688, 8640, -12480, -5760]

noncomputable def entryCheck (i j : Fin n) : Bool :=
  same (mul (diagonal i) (input (permAction r i) (permAction c j)))
    (sparseDot (lower i) (fun k => upper k j))

end PaperI.FiniteSlopes.Block6W10
