import PaperILean.FiniteSlopesRoot6Data

namespace PaperI.FiniteSlopes.Root6
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_10 : (factor 10).Separable := by
  apply separable_of_check (s := [23232, 38460, -9210, -337536, 87048]) (t := [541, -7166, -10502, -3030, 68346, -14508]) (c := 21609)
  · decide
  · rfl

end PaperI.FiniteSlopes.Root6
