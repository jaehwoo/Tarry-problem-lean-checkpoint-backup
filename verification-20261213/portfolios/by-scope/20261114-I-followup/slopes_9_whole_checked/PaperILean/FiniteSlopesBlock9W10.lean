import PaperILean.FiniteSlopesBlock9W10Rows0
import PaperILean.FiniteSlopesBlock9W10Rows4
import PaperILean.FiniteSlopesBlock9W10Rows8
import PaperILean.FiniteSlopesBlock9W10Rows12
import PaperILean.FiniteSlopesBlock9W10Rows16
import PaperILean.FiniteSlopesBlock9W10Rows20
import PaperILean.FiniteSlopesBlock9W10Rows24

namespace PaperI.FiniteSlopes.Block9W10
open DetCertificate

private theorem nonzero_diagonal : same (diagProd diagonal) [] = false := by decide

private theorem products : same (mul (diagProd diagonal) (scale (swapSign r * swapSign c) factor))
    (mul (diagProd (fun i => sparseEntry (lower i) i)) (diagProd (fun i => upper i i))) = true := by decide

private theorem is_lower (i j : Fin n) (h : i < j) : same (sparseEntry (lower i) j) [] = true := by
  have test : ∀ i j : Fin n, i < j → same (sparseEntry (lower i) j) [] = true := by decide
  exact test i j h

private theorem is_upper (i j : Fin n) (h : j < i) : same (upper i j) [] = true := by
  have test : ∀ i j : Fin n, j < i → same (upper i j) [] = true := by decide
  exact test i j h

private theorem entries (i : Fin n) : ∀ j, entryCheck i j = true := by
  fin_cases i
  · exact row_0
  · exact row_1
  · exact row_2
  · exact row_3
  · exact row_4
  · exact row_5
  · exact row_6
  · exact row_7
  · exact row_8
  · exact row_9
  · exact row_10
  · exact row_11
  · exact row_12
  · exact row_13
  · exact row_14
  · exact row_15
  · exact row_16
  · exact row_17
  · exact row_18
  · exact row_19
  · exact row_20
  · exact row_21
  · exact row_22
  · exact row_23
  · exact row_24

theorem determinant : (matrix input).det = decode factor :=
  det_of_scaled_LU input upper lower factor diagonal r c
    nonzero_diagonal is_lower is_upper (fun i j => entries i j) products

#print axioms determinant

end PaperI.FiniteSlopes.Block9W10
