import PaperILean.FiniteSlopesDegree7
import PaperILean.FiniteSlopesRoot7

namespace PaperI.FiniteSlopes.Actual7

theorem finite_degree_slope_selection : FiniteSlopeSelection 7 Root7.g :=
  finiteSlopes_from_source_data 7 Root7.g determinant_shape
    (by rw [Root7.degree_g]; decide) (by decide) Root7.eval_zero_g Root7.multiplicity_g

#print axioms finite_degree_slope_selection

end PaperI.FiniteSlopes.Actual7
