import HESplit
import HEColumn8_16

namespace PaperII.Finite78.C8_16

private theorem h0 : part 8 16 A 0 41 = true := by decide +kernel
private theorem h1 : part 8 16 A 41 41 = true := by decide +kernel
private theorem h2 : part 8 16 A 82 41 = true := by decide +kernel
private theorem h3 : part 8 16 A 123 41 = true := by decide +kernel

theorem matched : checkMatrix 8 16 A = true :=
  by
    have a := join_parts (n:=41) (m:=41) h0 h1
    have b := join_parts (n:=82) (m:=41) a h2
    have c := join_parts (n:=123) (m:=41) b h3
    exact of_parts (k:=8) (i:=16) (A:=A) c

#print axioms h0
#print axioms h1
#print axioms h2
#print axioms h3
#print axioms matched
end PaperII.Finite78.C8_16

