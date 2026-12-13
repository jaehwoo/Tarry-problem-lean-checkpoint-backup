import PaperILean.FiniteSlopesRoot8Bezout0
import PaperILean.FiniteSlopesRoot8Bezout1
import PaperILean.FiniteSlopesRoot8Bezout2
import PaperILean.FiniteSlopesRoot8Bezout3
import PaperILean.FiniteSlopesRoot8Bezout4
import PaperILean.FiniteSlopesRoot8Bezout5
import PaperILean.FiniteSlopesRoot8Bezout6
import PaperILean.FiniteSlopesRoot8Bezout7
import PaperILean.FiniteSlopesRoot8Bezout8
import PaperILean.FiniteSlopesRoot8Bezout9
import PaperILean.FiniteSlopesRoot8Bezout10
import PaperILean.FiniteSlopesRoot8Bezout11
import PaperILean.FiniteSlopesRoot8Bezout12
import PaperILean.FiniteSlopesRoot8Bezout13
import PaperILean.FiniteSlopesRoot8Bezout14
import PaperILean.FiniteSlopesRoot8Bezout15
import PaperILean.FiniteSlopesRoot8Bezout16
import PaperILean.FiniteSlopesRoot8Bezout17
import PaperILean.FiniteSlopesRoot8Bezout18

namespace PaperI.FiniteSlopes.Root8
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
  · intro j hj
    exact (False.elim (by
      have hjn : j.val < 19 := j.isLt
      change 18 < j.val at hj
      omega))

theorem distinct_separable : (∏ i : Fin n, factor i).Separable := by
  apply separable_prod _ all_separable
  intro i j hij
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h | h
  · exact coprime_lt i j h
  · exact (coprime_lt j i h).symm

theorem multiplicity_g (x : ℝ) (hx : x < 1/4) : g.rootMultiplicity x ≤ 2 := by
  rw [g_eq]
  apply multiplicity_le_two _ _ _ _ (by norm_num [scale]) distinct_separable
  intro i hi
  by_cases he : i = 3
  · subst i
    have hextra : factor 3 = X - 1 := by
      change (decode [-1, 1]).map (Int.castRingHom ℝ) = _
      norm_num [decode, sub_eq_add_neg, add_comm]
    have hs : (factor 3).eval x = 0 := hi
    rw [hextra] at hs
    simp at hs
    linarith
  · fin_cases i <;> (try decide) <;> exact (he rfl).elim

end PaperI.FiniteSlopes.Root8
