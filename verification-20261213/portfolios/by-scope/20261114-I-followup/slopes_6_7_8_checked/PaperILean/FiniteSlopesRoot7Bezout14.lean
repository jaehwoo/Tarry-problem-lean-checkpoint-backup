import PaperILean.FiniteSlopesRoot7Data

namespace PaperI.FiniteSlopes.Root7
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_14 : (factor 14).Separable := by
  apply separable_of_check (s := [1397088, 534432, -7456160, 6668000, 17976000, 6161600, 5735200]) (t := [-16701, -365333, -326224, 1437355, -743420, -2963900, -770200, -716900]) (c := 1397088)
  · decide
  · rfl

end PaperI.FiniteSlopes.Root7
