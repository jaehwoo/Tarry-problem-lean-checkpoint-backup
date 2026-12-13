import PaperILean.FiniteSlopesRoot8Data

namespace PaperI.FiniteSlopes.Root8
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_12 : (factor 12).Separable := by
  apply separable_of_check (s := [48, 48, 108]) (t := [5, -21, -12, -27]) (c := 28)
  · decide
  · rfl

theorem coprime_row_12 (j : Fin n) (h : 12 < j.val) : IsCoprime (factor 12) (factor j) := by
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
  · apply bezout (s := [6028, 18912, 1872, 11520]) (t := [881, -1848, -468, -2880]) (c := 6909)
    · decide
    · rfl
  · apply bezout (s := [-7738922974, 196541661965, 125287917230, -2196918449600, 2399046987100, 777843151900]) (t := [31036917946, -41275846185, -5896577826, -70005883671]) (c := 23297994972)
    · decide
    · rfl
  · apply bezout (s := [417462033952694, 1672263507182960, 1852603433422595, 6007308664878850, -6542567596981850, 5579167458489100]) (t := [16754638361839, -52679286457701, -23479503309666, -71732153037717]) (c := 434216672314533)
    · decide
    · rfl
  · apply bezout (s := [4952028374349995869, 19644050435565506496, 46038461047817769090, 69147317381852712205, 41983330442407940775, 20198706861532712625, -5624154201277078775]) (t := [-5674665581595551, 34550233521367305, 16882603667086059, 41320316580811191]) (c := 4957703039931591420)
    · decide
    · rfl
  · apply bezout (s := [-502445179105, 9504305420585, -19716890044555, 40472262070052, -34142514875110, -59314814867140, -288077318831500, 418607732379200, -48377054405800]) (t := [-919272761710, 3240631281615, 1510718154570, 4353934896522]) (c := 416827582605)
    · decide
    · rfl
  · apply bezout (s := [376071016739570800, 1517977702475171175, 3841834620951280875, 6773058902788977750, 4366641772612323750, 36446331390242463750, -10481914862221222500, -31130363024711475000, -62053142336381175000, 9531500682342125000]) (t := [2946038544023411, -28423828237005030, -16802504784049320, -34313402456431650]) (c := 379017055283594211)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root8
