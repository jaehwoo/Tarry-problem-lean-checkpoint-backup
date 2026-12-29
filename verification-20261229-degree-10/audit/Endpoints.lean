import HXRegular

/-! Inspect the assembled conclusions in a fresh Lean process. -/
open PaperII.Finite10 PaperII.XVChart

#check signed_minors
#check exact_complete_regular_minors
#check binding_case
#check new_case20
#check degree10_regular_estimate
#check regular_count_10

#print axioms signed_minors
#print axioms exact_complete_regular_minors
#print axioms binding_case
#print axioms new_case20
#print axioms degree10_regular_estimate
#print axioms regular_count_10
