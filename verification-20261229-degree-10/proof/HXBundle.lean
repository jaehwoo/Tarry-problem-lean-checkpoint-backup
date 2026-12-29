import HXFactor
namespace PaperII.Finite10.LU

abbrev checkSlice (test : Fin 285 → Prop) (k : Fin 15) : Prop :=
  ∀ j : Fin 19, test ⟨k.val * 19 + j.val, by omega⟩

theorem assemble {test : Fin 285 → Prop}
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
    : ∀ i, test i := by
  have h (j : Fin 15) : checkSlice test j := by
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
  intro i
  have hv := h ⟨i.val / 19, by omega⟩ ⟨i.val % 19, by omega⟩
  convert hv using 1
  apply Fin.ext
  dsimp only
  omega

#print axioms assemble
end PaperII.Finite10.LU
