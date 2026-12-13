import PaperILean.FiniteSlopesRoot7Data

namespace PaperI.FiniteSlopes.Root7
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_8 : (factor 8).Separable := by
  apply separable_of_check (s := [-81, 54]) (t := [2, 39, -18]) (c := 75)
  · decide
  · rfl

theorem coprime_row_8 (j : Fin n) (h : 8 < j.val) : IsCoprime (factor 8) (factor j) := by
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
  · apply bezout (s := [-154357028, -214323060, -74952360]) (t := [-16054947, -3086370, 4818366]) (c := 138302081)
    · decide
    · rfl
  · apply bezout (s := [-2833756, 6077964, 6998760, -22975920]) (t := [-1536183, -6793794, 3446388]) (c := 4369939)
    · decide
    · rfl
  · apply bezout (s := [-2868510500, 10263439500, -19348414200, 29536578000, -14611644000]) (t := [494172009, -1657908000, 657523980]) (c := 2374338491)
    · decide
    · rfl
  · apply bezout (s := [-4674170008, 14456317836, -19018212336, 11112784704, -580723776, 9187815744]) (t := [1278642753, 10662949836, -5168146356]) (c := 5952812761)
    · decide
    · rfl
  · apply bezout (s := [-26506761496, 98768616780, 596976811920, 1602160416000, -50447361600, 306458510400]) (t := [180109737, 14925698604, -6895316484]) (c := 26686871233)
    · decide
    · rfl
  · apply bezout (s := [-26792543198800, 63580649867976, 693639122956272, -2136570447037680, 2453131167636960, -522501793376400, 529243631740800, -108644400316800]) (t := [24979424748417, -16796979728424, 2444499007128]) (c := 51771967947217)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root7
