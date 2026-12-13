import PaperILean.FiniteSlopesDegree8
import PaperILean.FiniteSlopesRoot8

namespace PaperI.FiniteSlopes.Actual8

theorem finite_degree_slope_selection : FiniteSlopeSelection 8 Root8.g :=
  finiteSlopes_from_source_data 8 Root8.g determinant_shape
    (by rw [Root8.degree_g]; decide) (by decide) Root8.eval_zero_g Root8.multiplicity_g

#print axioms finite_degree_slope_selection

end PaperI.FiniteSlopes.Actual8
