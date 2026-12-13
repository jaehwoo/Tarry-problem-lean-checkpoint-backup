import PaperILean.FiniteSlopesDetCertificate

namespace PaperI.FiniteSlopes.Block7W13
open DetCertificate

abbrev n : ℕ := 2
noncomputable def input : Table n := table [[[1, 30, 90, 20], [6, 60, 60]],
[[0, 6, 60, 60], [1, 30, 90, 20]]]
noncomputable def lowerData : List (SparseRow n) := [[(0, [1])],
[(0, [1, 30, 90, 20]), (1, [1])]]
noncomputable def lower (i : Fin n) : SparseRow n := lowerData.getD i.val []
noncomputable def upper : Table n := table [[[6, 60, 60], [1, 30, 90, 20]],
[[], [-1, -24, -360, -1120, -2100, 0, -400]]]
noncomputable def diagonal : Fin n → Coeffs := vector [[1], [6, 60, 60]]
noncomputable def r : List (Fin n × Fin n) := []
noncomputable def c : List (Fin n × Fin n) := [(0,1)]
noncomputable def factor : Coeffs := [1, 24, 360, 1120, 2100, 0, 400]

noncomputable def entryCheck (i j : Fin n) : Bool :=
  same (mul (diagonal i) (input (permAction r i) (permAction c j)))
    (sparseDot (lower i) (fun k => upper k j))

end PaperI.FiniteSlopes.Block7W13
