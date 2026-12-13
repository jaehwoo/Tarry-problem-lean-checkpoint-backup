import PaperILean.FiniteSlopesDegree9
import PaperILean.FiniteSlopesRoot9

namespace PaperI.FiniteSlopes.Actual9

theorem finite_degree_slope_selection : FiniteSlopeSelection 9 Root9.g :=
  finiteSlopes_from_source_data 9 Root9.g determinant_shape
    (by rw [Root9.degree_g]; decide) (by decide) Root9.eval_zero_g Root9.multiplicity_g

#print axioms finite_degree_slope_selection

end PaperI.FiniteSlopes.Actual9
