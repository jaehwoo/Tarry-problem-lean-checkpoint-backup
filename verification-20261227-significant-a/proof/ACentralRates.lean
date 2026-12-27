import ACentralFlow

/-! I1609 and the triangular part of I1633. Each clock s is signed.
Capital letters denote the frozen nonzero rates. In the swapped
field T denotes the frozen Tx rate (1/β). -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (diagonalState)
namespace PaperII.AChart.Triangular

def centralRate (s a b d f : ℝ) : Gp := ![s*a,s*b,0,s*d,s,s*f]

def swappedRate (s a u f : ℝ) : Gp := ![s*a,0,s*u,s,0,s*f]

variable {s A B D F T M : ℝ}

theorem mixed_rates (hs : s ≠ 0) (hB : B ≠ 0) (hM : M ≠ 0) (a b d f : ℝ) :
    diagonalState (inverseAxes (s*M*B) s M) (centralRate s a b d f) =
      ![s*a/(M*B),b/B,0,M*d,1,s*f/M] := by
  ext j
  fin_cases j <;> simp [diagonalState,inverseAxes,centralRate] <;> field_simp <;> ring

theorem linear_rates (hs : s ≠ 0) (hA : A ≠ 0) (hD : D ≠ 0) (a b d f : ℝ) :
    diagonalState (inverseAxes (s^2*A) s (1/D)) (centralRate s a b d f) =
      ![a/A,b/(s*A*D),0,d/D,1,s*D*f] := by
  ext j
  fin_cases j <;> simp [diagonalState,inverseAxes,centralRate] <;> (try field_simp) <;> ring

theorem chain_rates (hs : s ≠ 0) (hA : A ≠ 0) (hD : D ≠ 0) (hF : F ≠ 0) (a b d f : ℝ) :
    diagonalState (inverseAxes (s^3*A*D*F) (s^2*D*F) (s*F)) (centralRate s a b d f) =
      ![a/A,b/(s*A*D),0,d/D,1/(s*D*F),f/F] := by
  ext j
  fin_cases j <;> simp [diagonalState,inverseAxes,centralRate] <;> field_simp <;> ring

theorem swapped_mixed_rates (hs : s ≠ 0) (hT : T ≠ 0) (hF : F ≠ 0) (a u f : ℝ) :
    diagonalState (inverseAxes (s*T) (s^2*F) (s*F)) (swappedRate s a u f) =
      ![s^2*F*a/T,0,u/T,1,0,f/F] := by
  ext j
  fin_cases j <;> simp [diagonalState,inverseAxes,swappedRate] <;> field_simp <;> ring

theorem swapped_chain_rates (hs : s ≠ 0) (hA : A ≠ 0) (hF : F ≠ 0) (a u f : ℝ) :
    diagonalState (inverseAxes (s^3*A*F) (s^2*F) (s*F)) (swappedRate s a u f) =
      ![a/A,0,u/(s^2*A*F),1,0,f/F] := by
  ext j
  fin_cases j <;> simp [diagonalState,inverseAxes,swappedRate] <;> field_simp <;> ring

#print axioms mixed_rates
#print axioms linear_rates
#print axioms chain_rates
#print axioms swapped_mixed_rates
#print axioms swapped_chain_rates
end PaperII.AChart.Triangular
