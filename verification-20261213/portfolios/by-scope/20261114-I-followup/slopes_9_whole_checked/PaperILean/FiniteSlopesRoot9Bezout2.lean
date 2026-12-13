import PaperILean.FiniteSlopesRoot9Data

namespace PaperI.FiniteSlopes.Root9
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_2 : (factor 2).Separable := by
  apply separable_of_check (s := [-4]) (t := [-3, 2]) (c := 5)
  · decide
  · rfl

theorem coprime_row_2 (j : Fin n) (h : 2 < j.val) : IsCoprime (factor 2) (factor j) := by
  fin_cases j
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · apply bezout (s := [4, 16]) (t := [11, -4]) (c := 15)
    · decide
    · rfl
  · apply bezout (s := [15, -25]) (t := [-13, 5]) (c := 2)
    · decide
    · rfl
  · apply bezout (s := [-3, 10]) (t := [14, -5]) (c := 11)
    · decide
    · rfl
  · apply bezout (s := [74, 24]) (t := [35, -12]) (c := 109)
    · decide
    · rfl
  · apply bezout (s := [14, -28, 5]) (t := [13, -5]) (c := 1)
    · decide
    · rfl
  · apply bezout (s := [23296, 41860, 17885]) (t := [1359, -511]) (c := 24655)
    · decide
    · rfl
  · apply bezout (s := [-119, 504, 366]) (t := [160, -61]) (c := 41)
    · decide
    · rfl
  · apply bezout (s := [26950, 44380, 9200]) (t := [1231, -460]) (c := 28181)
    · decide
    · rfl
  · apply bezout (s := [-14, 73, -10, -195]) (t := [-34, 13]) (c := 20)
    · decide
    · rfl
  · apply bezout (s := [3186216, 8467242, 11112570, 3655260]) (t := [15239, -5802]) (c := 3201455)
    · decide
    · rfl
  · apply bezout (s := [5704, 22720, -33540, 53880]) (t := [2355, -898]) (c := 8059)
    · decide
    · rfl
  · apply bezout (s := [3635, 8350, 3100, 8475, -5375]) (t := [-554, 215]) (c := 4189)
    · decide
    · rfl
  · apply bezout (s := [99155, 260300, 289500, 254200, -96500]) (t := [-2542, 965]) (c := 101697)
    · decide
    · rfl
  · apply bezout (s := [332, -2025, 4360, -3075, 16100, -6150]) (t := [-322, 123]) (c := 10)
    · decide
    · rfl
  · apply bezout (s := [346, 4765, 2768, -1488, -69984, 15156]) (t := [1102, -421]) (c := 1448)
    · decide
    · rfl
  · apply bezout (s := [3730215, 19509250, 28660950, -233799425, 779097375, -394644250, -1033173750]) (t := [-1545644, 590385]) (c := 5275859)
    · decide
    · rfl
  · apply bezout (s := [15867572, 46643422, 85892835, 169958460, -51886100, 219461200, -135673650]) (t := [-144953, 55377]) (c := 16012525)
    · decide
    · rfl
  · apply bezout (s := [-3471, 33803, -118606, 203715, -163010, 73175, 13025, 34100]) (t := [3571, -1364]) (c := 100)
    · decide
    · rfl
  · apply bezout (s := [20971471748, 62459235356, 154269520328, 300132492380, 340561912880, 217281822100, 6830830300, 17889939200]) (t := [9558977, -3651008]) (c := 20981030725)
    · decide
    · rfl
  · apply bezout (s := [22365818, 821823311, -1073537185, 4399037570, -3787853975, -9915816525, -97992897200, 751917620125, -969062142500, 614419335000, 32842240000, 85982102500]) (t := [90041627, -34392841]) (c := 112407445)
    · decide
    · rfl
  · apply bezout (s := [24767993734, 73692067123, 189913286645, 439592996610, 675003644450, 1530372289425, 1001858408775, -474027930250, -2070552054375, 7483214676875, 235333157500, 616110473125]) (t := [52669331, -20117893]) (c := 24820663065)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root9
