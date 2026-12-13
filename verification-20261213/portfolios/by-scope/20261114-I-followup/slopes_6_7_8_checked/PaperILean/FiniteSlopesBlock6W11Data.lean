import PaperILean.FiniteSlopesDetCertificate

namespace PaperI.FiniteSlopes.Block6W11
open DetCertificate

abbrev n : ℕ := 2
noncomputable def input : Table n := table [[[1, 20, 30], [5, 30, 10]],
[[0, 5, 30, 10], [1, 20, 30]]]
noncomputable def lowerData : List (SparseRow n) := [[(0, [1])],
[(0, [0, 5, 30, 10]), (1, [1])]]
noncomputable def lower (i : Fin n) : SparseRow n := lowerData.getD i.val []
noncomputable def upper : Table n := table [[[1, 20, 30], [5, 30, 10]],
[[], [1, 15, 160, 200, 300, -100]]]
noncomputable def diagonal : Fin n → Coeffs := vector [[1], [1, 20, 30]]
noncomputable def r : List (Fin n × Fin n) := []
noncomputable def c : List (Fin n × Fin n) := []
noncomputable def factor : Coeffs := [1, 15, 160, 200, 300, -100]

noncomputable def entryCheck (i j : Fin n) : Bool :=
  same (mul (diagonal i) (input (permAction r i) (permAction c j)))
    (sparseDot (lower i) (fun k => upper k j))

end PaperI.FiniteSlopes.Block6W11
