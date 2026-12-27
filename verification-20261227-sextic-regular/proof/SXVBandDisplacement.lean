import DBandDisplacement

/-! II1353–1360. The large-w rows all have negative powers of w,
including the u < 1 range whose first band labels the product uw. -/
noncomputable section
open Finset
namespace PaperII.SVChart

abbrev index := DChart.index
abbrev geo := DChart.geo
export DChart (index_bounds geo_sum geo_power geo_nonneg)

/-- Same interface for all physical cutoffs. The argument k is unnecessary
for the sextic sum, since a forward geometric bound suffices. -/
def tail (_k j : ℕ) := geo j

theorem geo_le_tail (k j : ℕ) : geo j ≤ tail k j := le_rfl

theorem tail_nonneg (k j : ℕ) : 0 ≤ tail k j := geo_nonneg _

theorem tail_sum (I : Finset ℕ) (k : ℕ) : ∑ j ∈ I, tail k j ≤ 6 := by
  exact (geo_sum I).trans (by norm_num)

#print axioms geo_le_tail
#print axioms tail_nonneg
#print axioms tail_sum
end PaperII.SVChart
