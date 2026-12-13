import PaperILean.FiniteSlopesRoot8Data

namespace PaperI.FiniteSlopes.Root8
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_15 : (factor 15).Separable := by
  apply separable_of_check (s := [385065, -232050, 6660570, -8320200, 6518400]) (t := [-942, -213515, 77140, -1660470, 1658300, -1086400]) (c := 382239)
  · decide
  · rfl

theorem coprime_row_15 (j : Fin n) (h : 15 < j.val) : IsCoprime (factor 15) (factor j) := by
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
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · apply bezout (s := [224628908, 1387200451, 3764403685, 206239530, 225408575, -1807421350, 318972850]) (t := [60648377, -61606020, 473610760, -736502900, 577136700, -182270200]) (c := 163980531)
    · decide
    · rfl
  · apply bezout (s := [27573903245522, -165421650715883, 407414845476607, -609508517300066, 145608433995490, -79766993481980, 5025344395701900, -5559679475695400, 625036728891400]) (t := [-85562098114057, -852758824005830, -547358503789160, -5809664430292800, 6103328063069300, -4375257102239800]) (c := 113136001359579)
    · decide
    · rfl
  · apply bezout (s := [-85776175, -754770080, -4144970075, 32193283675, -72837487175, 93587353750, 58607500, 64438652500, -171677277500, 23210255000]) (t := [502034446, -1498073625, 4174524620, -13614671350, 12325845000, -6498871400]) (c := 416258271)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root8
