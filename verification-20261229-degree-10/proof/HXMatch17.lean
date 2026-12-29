import HXSplit
import HXColumn17
namespace PaperII.Finite10.C17
private theorem step0 : part 17 A 0 19 = true := by decide +kernel
#print axioms step0
private theorem step19 : part 17 A 19 19 = true := by decide +kernel
#print axioms step19
private theorem step38 : part 17 A 38 19 = true := by decide +kernel
#print axioms step38
private theorem step57 : part 17 A 57 19 = true := by decide +kernel
#print axioms step57
private theorem step76 : part 17 A 76 19 = true := by decide +kernel
#print axioms step76
private theorem step95 : part 17 A 95 19 = true := by decide +kernel
#print axioms step95
private theorem step114 : part 17 A 114 19 = true := by decide +kernel
#print axioms step114
private theorem step133 : part 17 A 133 19 = true := by decide +kernel
#print axioms step133
private theorem step152 : part 17 A 152 19 = true := by decide +kernel
#print axioms step152
private theorem step171 : part 17 A 171 19 = true := by decide +kernel
#print axioms step171
private theorem step190 : part 17 A 190 19 = true := by decide +kernel
#print axioms step190
private theorem step209 : part 17 A 209 19 = true := by decide +kernel
#print axioms step209
private theorem step228 : part 17 A 228 19 = true := by decide +kernel
#print axioms step228
private theorem step247 : part 17 A 247 19 = true := by decide +kernel
#print axioms step247
private theorem step266 : part 17 A 266 19 = true := by decide +kernel
#print axioms step266
theorem matched : checkMatrix 17 A = true :=
  of_parts (join_parts (n := 266) (m := 19) (join_parts (n := 247) (m := 19) (join_parts (n := 228) (m := 19) (join_parts (n := 209) (m := 19) (join_parts (n := 190) (m := 19) (join_parts (n := 171) (m := 19) (join_parts (n := 152) (m := 19) (join_parts (n := 133) (m := 19) (join_parts (n := 114) (m := 19) (join_parts (n := 95) (m := 19) (join_parts (n := 76) (m := 19) (join_parts (n := 57) (m := 19) (join_parts (n := 38) (m := 19) (join_parts (n := 19) (m := 19) step0 step19) step38) step57) step76) step95) step114) step133) step152) step171) step190) step209) step228) step247) step266)
#print axioms matched
end PaperII.Finite10.C17
