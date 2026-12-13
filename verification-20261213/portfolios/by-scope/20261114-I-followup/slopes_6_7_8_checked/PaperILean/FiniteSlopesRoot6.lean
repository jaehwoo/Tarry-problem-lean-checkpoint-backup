import PaperILean.FiniteSlopesRoot6Bezout0
import PaperILean.FiniteSlopesRoot6Bezout1
import PaperILean.FiniteSlopesRoot6Bezout2
import PaperILean.FiniteSlopesRoot6Bezout3
import PaperILean.FiniteSlopesRoot6Bezout4
import PaperILean.FiniteSlopesRoot6Bezout5
import PaperILean.FiniteSlopesRoot6Bezout6
import PaperILean.FiniteSlopesRoot6Bezout7
import PaperILean.FiniteSlopesRoot6Bezout8
import PaperILean.FiniteSlopesRoot6Bezout9
import PaperILean.FiniteSlopesRoot6Bezout10

namespace PaperI.FiniteSlopes.Root6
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
  · intro j hj
    exact (False.elim (by
      have hjn : j.val < 11 := j.isLt
      change 10 < j.val at hj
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

end PaperI.FiniteSlopes.Root6
