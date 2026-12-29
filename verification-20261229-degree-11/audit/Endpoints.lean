import HLRegular

/-! Inspect the assembled conclusions in a fresh Lean process. -/
open PaperII.Finite11 PaperII.LVChart

#check signed_minors
#check exact_complete_regular_minors
#check binding_case
#check new_case20
#check degree11_regular_estimate
#check regular_count_11

#print axioms signed_minors
#print axioms exact_complete_regular_minors
#print axioms binding_case
#print axioms new_case20
#print axioms degree11_regular_estimate
#print axioms regular_count_11
