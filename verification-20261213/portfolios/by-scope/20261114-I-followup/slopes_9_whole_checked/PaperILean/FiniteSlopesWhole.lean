import PaperILean.FiniteSlopesComplete6
import PaperILean.FiniteSlopesComplete7
import PaperILean.FiniteSlopesComplete8
import PaperILean.FiniteSlopesComplete9

namespace PaperI.FiniteSlopes

open scoped Polynomial

/-- The actual supplementary polynomial in the only degrees covered by I2440–2449. -/
noncomputable def manuscriptG (D : ℕ) : ℝ[X] :=
  match D with
  | 6 => Root6.g
  | 7 => Root7.g
  | 8 => Root8.g
  | 9 => Root9.g
  | _ => 0

/-- Finite-degree slope selection, Paper I I2440–2449. -/
theorem finite_degree_slope_selection (D : ℕ) (hsmall : 6 ≤ D) (hlarge : D ≤ 9) :
    FiniteSlopeSelection D (manuscriptG D) := by
  interval_cases D
  · exact Actual6.finite_degree_slope_selection
  · exact Actual7.finite_degree_slope_selection
  · exact Actual8.finite_degree_slope_selection
  · exact Actual9.finite_degree_slope_selection

#print axioms finite_degree_slope_selection

end PaperI.FiniteSlopes
