import PaperILean.FiniteSlopesRoot8Data

namespace PaperI.FiniteSlopes.Root8
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_18 : (factor 18).Separable := by
  apply separable_of_check (s := [1278548423, -4509637220, -10751011290, 49010897600, -127414139300, -22258830000, -17396467000, 340078816000, -53455020000]) (t := [-5954722, -269435983, 1074601325, 3267680780, -9527790610, 21373424600, 2468806100, 1971500000, -37749733000, 5345502000]) (c := 1248774813)
  · decide
  · rfl

end PaperI.FiniteSlopes.Root8
