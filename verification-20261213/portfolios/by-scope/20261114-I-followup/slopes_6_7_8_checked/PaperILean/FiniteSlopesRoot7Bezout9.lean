import PaperILean.FiniteSlopesRoot7Data

namespace PaperI.FiniteSlopes.Root7
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_9 : (factor 9).Separable := by
  apply separable_of_check (s := [-180, -210]) (t := [9, 95, 70]) (c := 198)
  · decide
  · rfl

theorem coprime_row_9 (j : Fin n) (h : 9 < j.val) : IsCoprime (factor 9) (factor j) := by
  fin_cases j
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · apply bezout (s := [179, -609, -252, 1890]) (t := [-2401, -7497, -4410]) (c := 2580)
    · decide
    · rfl
  · apply bezout (s := [-565, -12775, 15750, -50750, 34300]) (t := [-7693, -36505, -24010]) (c := 7128)
    · decide
    · rfl
  · apply bezout (s := [5461782537, -20694737217, 29644088978, -19109159398, -1130252424, -15544462472]) (t := [52826363499, 213910778655, 136014046630]) (c := 58288146036)
    · decide
    · rfl
  · apply bezout (s := [-492741, -8488445, -27318130, -51243150, 9800, -9770600]) (t := [1002393, 5126135, 3419710]) (c := 509652)
    · decide
    · rfl
  · apply bezout (s := [-48472033221, 25276715002, -1617401639238, -836688076700, 8948159575460, -13750431479400, -534202870600, -3473481286800]) (t := [594949258449, 2010548680280, 1215718450380]) (c := 546477225228)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root7
