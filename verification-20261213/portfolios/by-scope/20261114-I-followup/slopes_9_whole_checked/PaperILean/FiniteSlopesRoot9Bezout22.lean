import PaperILean.FiniteSlopesRoot9Data

namespace PaperI.FiniteSlopes.Root9
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_22 : (factor 22).Separable := by
  apply separable_of_check (s := [57999096944, -44514212640, 912010278160, -1002698033400, -6934452180600, -41455340110800, 241272686377000, -332478893415000, 203959441085000, 5991057540000, 34960782210000]) (t := [3858153058, -28839996002, 44206877900, -226647667565, 100125693750, 947401443250, 6760392398650, -31034043605875, 37321005335000, -20395585027500, -499254795000, -2913398517500]) (c := 27133872480)
  · decide
  · rfl

theorem coprime_row_22 (j : Fin n) (h : 22 < j.val) : IsCoprime (factor 22) (factor j) := by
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
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · apply bezout (s := [154429748342671615096, 1282928929209219321432, 5241738973937000801180, 13139331395609345583440, 34623238286215083074925, 69999555328988648097700, 30569002185870477990850, -71834741998819471896000, -10854786640513132240000, 272432864205900721557500, 14096446023830929998750, 22498561433140514680000]) (t := [-4050484617935931601, 1114872947384778548, -40795894108114334030, -150861678216372233440, 508665399789446144700, 1950763698682326977300, -3975894209797756343350, -9254815084290795464000, 17659460029266193495000, -13056331186954950870000, -1150730287659667755000, -1836617259848205280000]) (c := 150379263724735683495)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root9
