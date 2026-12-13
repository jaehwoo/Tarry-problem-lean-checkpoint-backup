import PaperILean.FiniteSlopesDetCertificate

namespace PaperI.FiniteSlopes.Block9W17
open DetCertificate

abbrev n : ℕ := 2
noncomputable def input : Table n := table [[[1, 56, 420, 560, 70], [8, 168, 560, 280]],
[[0, 8, 168, 560, 280], [1, 56, 420, 560, 70]]]
noncomputable def lowerData : List (SparseRow n) := [[(0, [1])],
[(0, [1, 56, 420, 560, 70]), (1, [1])]]
noncomputable def lower (i : Fin n) : SparseRow n := lowerData.getD i.val []
noncomputable def upper : Table n := table [[[8, 168, 560, 280], [1, 56, 420, 560, 70]],
[[], [-1, -48, -1288, -10976, -46620, -70560, -58800, 0, -4900]]]
noncomputable def diagonal : Fin n → Coeffs := vector [[1], [8, 168, 560, 280]]
noncomputable def r : List (Fin n × Fin n) := []
noncomputable def c : List (Fin n × Fin n) := [(0,1)]
noncomputable def factor : Coeffs := [1, 48, 1288, 10976, 46620, 70560, 58800, 0, 4900]

noncomputable def entryCheck (i j : Fin n) : Bool :=
  same (mul (diagonal i) (input (permAction r i) (permAction c j)))
    (sparseDot (lower i) (fun k => upper k j))

end PaperI.FiniteSlopes.Block9W17
