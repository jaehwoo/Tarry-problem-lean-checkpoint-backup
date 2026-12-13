import PaperILean.FiniteSlopesDegree6
import PaperILean.FiniteSlopesRoot6

namespace PaperI.FiniteSlopes.Actual6

theorem finite_degree_slope_selection : FiniteSlopeSelection 6 Root6.g :=
  finiteSlopes_from_source_data 6 Root6.g determinant_shape
    (by rw [Root6.degree_g]; decide) (by decide) Root6.eval_zero_g Root6.multiplicity_g

#print axioms finite_degree_slope_selection

end PaperI.FiniteSlopes.Actual6
