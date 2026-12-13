import PaperILean.FiniteSlopesDetCertificate

namespace PaperI.FiniteSlopes.Block9W4
open DetCertificate

abbrev n : ℕ := 9
noncomputable def input : Table n := table [[[1], [1], [], [], [1], [], [], [], []],
[[2], [1], [1], [], [], [1], [], [], []],
[[1, 2], [0, 1], [1], [1], [], [], [1], [], []],
[[0, 2], [], [0, 1], [1], [], [], [], [1], []],
[[0, 0, 1], [], [], [0, 1], [], [], [], [], [1]],
[[2], [], [], [], [], [], [], [], []],
[[2], [1], [], [], [], [], [], [], []],
[[2], [], [1], [], [], [], [], [], []],
[[0, 2], [], [], [1], [], [], [], [], []]]
noncomputable def lowerData : List (SparseRow n) := [[(0, [1])],
[(1, [1])],
[(2, [1])],
[(3, [1])],
[(4, [1])],
[(5, [1])],
[(5, [1]), (6, [1])],
[(5, [1]), (7, [1])],
[(5, [0, 1]), (8, [1])]]
noncomputable def lower (i : Fin n) : SparseRow n := lowerData.getD i.val []
noncomputable def upper : Table n := table [[[1], [], [], [], [], [1], [1], [], []],
[[], [1], [], [], [], [2], [1], [1], []],
[[], [], [1], [], [], [1, 2], [0, 1], [1], [1]],
[[], [], [], [1], [], [0, 2], [], [0, 1], [1]],
[[], [], [], [], [1], [0, 0, 1], [], [], [0, 1]],
[[], [], [], [], [], [2], [], [], []],
[[], [], [], [], [], [], [1], [], []],
[[], [], [], [], [], [], [], [1], []],
[[], [], [], [], [], [], [], [], [1]]]
noncomputable def diagonal : Fin n → Coeffs := vector [[1], [1], [1], [1], [1], [1], [1], [1], [1]]
noncomputable def r : List (Fin n × Fin n) := []
noncomputable def c : List (Fin n × Fin n) := [(0,4), (1,5), (2,6), (3,7), (4,8), (5,8), (6,8), (7,8)]
noncomputable def factor : Coeffs := [2]

noncomputable def entryCheck (i j : Fin n) : Bool :=
  same (mul (diagonal i) (input (permAction r i) (permAction c j)))
    (sparseDot (lower i) (fun k => upper k j))

end PaperI.FiniteSlopes.Block9W4
