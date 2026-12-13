import PaperILean.FiniteSlopesDetCertificate

namespace PaperI.FiniteSlopes.Block6W9
open DetCertificate

abbrev n : ℕ := 6
noncomputable def input : Table n := table [[[4, 12], [6, 4], [1, 6], [3, 3], [3], [1]],
[[1, 12, 6], [4, 12], [0, 3, 3], [1, 6], [3, 3], [3]],
[[0, 4, 12], [1, 12, 6], [0, 0, 3], [0, 3, 3], [1, 6], [3, 3]],
[[0, 0, 6, 4], [0, 4, 12], [0, 0, 0, 1], [0, 0, 3], [0, 3, 3], [1, 6]],
[[12, 24], [24], [0, 6], [6], [6], []],
[[0, 24], [12, 24], [], [0, 6], [6], [6]]]
noncomputable def lowerData : List (SparseRow n) := [[(0, [1])],
[(1, [1])],
[(0, [3]), (1, [1, 3]), (2, [6])],
[(0, [1, 1]), (2, [4, -6]), (3, [2])],
[(0, [-7, 0, 42]), (1, [-21, -14, 126, 84]), (2, [-42, -84, 252, 504]), (3, [12, -96, -144]), (4, [6])],
[(0, [-49, -287, 350, 2436, 3192, -5796, -21168, 9072]), (1, [0, 49, 140, -329, -1512, -1428, 4788, 9828, -4536]), (2, [-294, -546, 3696, 6972, -6048, -47880, -24192, 154224, -54432]), (3, [-168, -648, 648, 5304, 7200, -10800, -36288, 15552]), (4, [0, 12, 42, 24, -324, -144]), (5, [-42, 0, 252])]]
noncomputable def lower (i : Fin n) : SparseRow n := lowerData.getD i.val []
noncomputable def upper : Table n := table [[[6], [0, 6], [6], [12, 24], [], [0, 24]],
[[], [6], [6], [24], [0, 6], [12, 24]],
[[], [], [-1], [-6, -12], [0, 2], [-1, -10, -6]],
[[], [], [], [7, 0, -42], [0, -4, 9], [2, 9, -18, -18]],
[[], [], [], [], [-7, 1, 2, 90, -36], [3, -14, 60, 48, 36, 72]],
[[], [], [], [], [], [-1, 3, -13, 4, -96, 148, -276, 720, -144]]]
noncomputable def diagonal : Fin n → Coeffs := vector [[1], [1], [6], [2], [-42, 0, 252], [-294, 42, 1848, 3528, -2016, -22680, 9072]]
noncomputable def r : List (Fin n × Fin n) := [(0,5), (1,4), (2,4), (3,4), (4,5)]
noncomputable def c : List (Fin n × Fin n) := [(0,5), (1,3), (2,4)]
noncomputable def factor : Coeffs := [36, -108, 468, -144, 3456, -5328, 9936, -25920, 5184]

noncomputable def entryCheck (i j : Fin n) : Bool :=
  same (mul (diagonal i) (input (permAction r i) (permAction c j)))
    (sparseDot (lower i) (fun k => upper k j))

end PaperI.FiniteSlopes.Block6W9
