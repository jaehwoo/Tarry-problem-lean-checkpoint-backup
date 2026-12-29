import HLFactor
namespace PaperII.Finite11.LU

abbrev checkSlice (test : Fin 363 → Prop) (k : Fin 33) : Prop :=
  ∀ j : Fin 11, test ⟨k.val * 11 + j.val, by omega⟩

theorem assemble {test : Fin 363 → Prop}
    (h0 : checkSlice test 0)
    (h1 : checkSlice test 1)
    (h2 : checkSlice test 2)
    (h3 : checkSlice test 3)
    (h4 : checkSlice test 4)
    (h5 : checkSlice test 5)
    (h6 : checkSlice test 6)
    (h7 : checkSlice test 7)
    (h8 : checkSlice test 8)
    (h9 : checkSlice test 9)
    (h10 : checkSlice test 10)
    (h11 : checkSlice test 11)
    (h12 : checkSlice test 12)
    (h13 : checkSlice test 13)
    (h14 : checkSlice test 14)
    (h15 : checkSlice test 15)
    (h16 : checkSlice test 16)
    (h17 : checkSlice test 17)
    (h18 : checkSlice test 18)
    (h19 : checkSlice test 19)
    (h20 : checkSlice test 20)
    (h21 : checkSlice test 21)
    (h22 : checkSlice test 22)
    (h23 : checkSlice test 23)
    (h24 : checkSlice test 24)
    (h25 : checkSlice test 25)
    (h26 : checkSlice test 26)
    (h27 : checkSlice test 27)
    (h28 : checkSlice test 28)
    (h29 : checkSlice test 29)
    (h30 : checkSlice test 30)
    (h31 : checkSlice test 31)
    (h32 : checkSlice test 32)
    : ∀ i, test i := by
  have h (j : Fin 33) : checkSlice test j := by
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact h9
    · exact h10
    · exact h11
    · exact h12
    · exact h13
    · exact h14
    · exact h15
    · exact h16
    · exact h17
    · exact h18
    · exact h19
    · exact h20
    · exact h21
    · exact h22
    · exact h23
    · exact h24
    · exact h25
    · exact h26
    · exact h27
    · exact h28
    · exact h29
    · exact h30
    · exact h31
    · exact h32
  intro i
  have hv := h ⟨i.val / 11, by omega⟩ ⟨i.val % 11, by omega⟩
  convert hv using 1
  apply Fin.ext
  dsimp only
  omega

#print axioms assemble
end PaperII.Finite11.LU
