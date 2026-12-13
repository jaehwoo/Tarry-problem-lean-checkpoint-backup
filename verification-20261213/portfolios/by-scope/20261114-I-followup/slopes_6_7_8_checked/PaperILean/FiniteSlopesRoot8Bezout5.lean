import PaperILean.FiniteSlopesRoot8Data

namespace PaperI.FiniteSlopes.Root8
open Polynomial DetCertificate RootCertificate
open scoped BigOperators

theorem separable_5 : (factor 5).Separable := by
  apply separable_of_check (s := [237, -42]) (t := [41, -121, 14]) (c := 9)
  · decide
  · rfl

theorem coprime_row_5 (j : Fin n) (h : 5 < j.val) : IsCoprime (factor 5) (factor j) := by
  fin_cases j
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · exact (False.elim (by simpa using h))
  · apply bezout (s := [10, 9, 2]) (t := [19, 6, -1]) (c := 9)
    · decide
    · rfl
  · apply bezout (s := [-43695, -78925, -13000]) (t := [13764, -23215, 2600]) (c := 57459)
    · decide
    · rfl
  · apply bezout (s := [5085, -64368, 55566]) (t := [-22202, 28272, -3087]) (c := 17117)
    · decide
    · rfl
  · apply bezout (s := [408, -1425, 820, -1090]) (t := [417, -954, 109]) (c := 9)
    · decide
    · rfl
  · apply bezout (s := [-1818, -9315, 6610, -6790]) (t := [3843, -6093, 679]) (c := 5661)
    · decide
    · rfl
  · apply bezout (s := [-680829674, -2781157470, -3087335160, -377888980]) (t := [24133729, -47668250, 5398414]) (c := 704963403)
    · decide
    · rfl
  · apply bezout (s := [41947, -53313, -5625, -90324]) (t := [53824, -89699, 10036]) (c := 11877)
    · decide
    · rfl
  · apply bezout (s := [-720692, -2887620, -233424, -1760544]) (t := [233773, -433652, 48904]) (c := 954465)
    · decide
    · rfl
  · apply bezout (s := [336172, -2208945, -2115790, 29589800, -35163300, -11230700]) (t := [538321, -996051, 112307]) (c := 202149)
    · decide
    · rfl
  · apply bezout (s := [-1912304617, -11217996005, -9751513310, -56794525550, 60454158800, -46524893800]) (t := [280225262, -584844089, 66464134]) (c := 2192529879)
    · decide
    · rfl
  · apply bezout (s := [-3901689588790, -22072161005727, -71333634708315, -136076191277635, -87021252018750, -47628075774825, 12640421468675]) (t := [-40812861311, 90473618872, -10318711403]) (c := 3942502450101)
    · decide
    · rfl
  · apply bezout (s := [8993, -57217, 163965, -224041, 258005, 292020, 1898300, -2805100, 324900]) (t := [-9236, 28051, -3249]) (c := 243)
    · decide
    · rfl
  · apply bezout (s := [-62273791225, -352290448375, -1289851198225, -3079945791250, 2751839456375, -19824752370625, 1619844327500, 7968067070000, 33417434412500, -4941329212500]) (t := [7734467222, -17320037135, 1976531685]) (c := 70008258447)
    · decide
    · rfl

end PaperI.FiniteSlopes.Root8
