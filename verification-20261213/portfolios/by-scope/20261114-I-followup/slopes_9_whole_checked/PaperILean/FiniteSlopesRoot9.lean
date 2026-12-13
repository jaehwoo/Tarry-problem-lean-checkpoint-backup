import PaperILean.FiniteSlopesRoot9Bezout0
import PaperILean.FiniteSlopesRoot9Bezout1
import PaperILean.FiniteSlopesRoot9Bezout2
import PaperILean.FiniteSlopesRoot9Bezout3
import PaperILean.FiniteSlopesRoot9Bezout4
import PaperILean.FiniteSlopesRoot9Bezout5
import PaperILean.FiniteSlopesRoot9Bezout6
import PaperILean.FiniteSlopesRoot9Bezout7
import PaperILean.FiniteSlopesRoot9Bezout8
import PaperILean.FiniteSlopesRoot9Bezout9
import PaperILean.FiniteSlopesRoot9Bezout10
import PaperILean.FiniteSlopesRoot9Bezout11
import PaperILean.FiniteSlopesRoot9Bezout12
import PaperILean.FiniteSlopesRoot9Bezout13
import PaperILean.FiniteSlopesRoot9Bezout14
import PaperILean.FiniteSlopesRoot9Bezout15
import PaperILean.FiniteSlopesRoot9Bezout16
import PaperILean.FiniteSlopesRoot9Bezout17
import PaperILean.FiniteSlopesRoot9Bezout18
import PaperILean.FiniteSlopesRoot9Bezout19
import PaperILean.FiniteSlopesRoot9Bezout20
import PaperILean.FiniteSlopesRoot9Bezout21
import PaperILean.FiniteSlopesRoot9Bezout22
import PaperILean.FiniteSlopesRoot9Bezout23

namespace PaperI.FiniteSlopes.Root9
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

private theorem all_separable (i : Fin n) : (factor i).Separable := by
  fin_cases i
  · exact separable_0
  · exact separable_1
  · exact separable_2
  · exact separable_3
  · exact separable_4
  · exact separable_5
  · exact separable_6
  · exact separable_7
  · exact separable_8
  · exact separable_9
  · exact separable_10
  · exact separable_11
  · exact separable_12
  · exact separable_13
  · exact separable_14
  · exact separable_15
  · exact separable_16
  · exact separable_17
  · exact separable_18
  · exact separable_19
  · exact separable_20
  · exact separable_21
  · exact separable_22
  · exact separable_23

private theorem coprime_lt (i j : Fin n) (h : i.val < j.val) : IsCoprime (factor i) (factor j) := by
  revert j
  fin_cases i
  · exact coprime_row_0
  · exact coprime_row_1
  · exact coprime_row_2
  · exact coprime_row_3
  · exact coprime_row_4
  · exact coprime_row_5
  · exact coprime_row_6
  · exact coprime_row_7
  · exact coprime_row_8
  · exact coprime_row_9
  · exact coprime_row_10
  · exact coprime_row_11
  · exact coprime_row_12
  · exact coprime_row_13
  · exact coprime_row_14
  · exact coprime_row_15
  · exact coprime_row_16
  · exact coprime_row_17
  · exact coprime_row_18
  · exact coprime_row_19
  · exact coprime_row_20
  · exact coprime_row_21
  · exact coprime_row_22
  · intro j hj
    exact (False.elim (by
      have hjn : j.val < 24 := j.isLt
      change 23 < j.val at hj
      omega))

theorem distinct_separable : (∏ i : Fin n, factor i).Separable := by
  apply separable_prod _ all_separable
  intro i j hij
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h | h
  · exact coprime_lt i j h
  · exact (coprime_lt j i h).symm

theorem multiplicity_g (x : ℝ) (_hx : x < 1/4) : g.rootMultiplicity x ≤ 2 := by
  rw [g_eq]
  apply multiplicity_le_two _ _ _ _ (by norm_num [scale]) distinct_separable
  intro i hi
  fin_cases i <;> decide

end PaperI.FiniteSlopes.Root9
