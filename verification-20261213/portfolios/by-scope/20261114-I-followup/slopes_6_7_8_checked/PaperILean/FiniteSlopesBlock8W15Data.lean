import PaperILean.FiniteSlopesDetCertificate

namespace PaperI.FiniteSlopes.Block8W15
open DetCertificate

abbrev n : ℕ := 2
noncomputable def input : Table n := table [[[1, 42, 210, 140], [7, 105, 210, 35]],
[[0, 7, 105, 210, 35], [1, 42, 210, 140]]]
noncomputable def lowerData : List (SparseRow n) := [[(0, [1])],
[(0, [0, 7, 105, 210, 35]), (1, [1])]]
noncomputable def lower (i : Fin n) : SparseRow n := lowerData.getD i.val []
noncomputable def upper : Table n := table [[[1, 42, 210, 140], [7, 105, 210, 35]],
[[], [1, 35, 714, 3955, 11270, 7350, 4900, -1225]]]
noncomputable def diagonal : Fin n → Coeffs := vector [[1], [1, 42, 210, 140]]
noncomputable def r : List (Fin n × Fin n) := []
noncomputable def c : List (Fin n × Fin n) := []
noncomputable def factor : Coeffs := [1, 35, 714, 3955, 11270, 7350, 4900, -1225]

noncomputable def entryCheck (i j : Fin n) : Bool :=
  same (mul (diagonal i) (input (permAction r i) (permAction c j)))
    (sparseDot (lower i) (fun k => upper k j))

end PaperI.FiniteSlopes.Block8W15
