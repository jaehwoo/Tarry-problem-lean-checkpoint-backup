import DMotion

/-! I1539 and II845. The signed sampling increment multiplies
the body velocity and both derivatives of the moving gauge.
The gauge values themselves stay unchanged. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.DChart

theorem movedRate_zero_gauge (v : Gp) : movedRate v 0 0 0 0 = v := by
  ext i
  fin_cases i <;> simp [movedRate]

theorem movedRate_smul (v : Gp) (b e db de d : ℝ) :
    movedRate (d • v) b e (d*db) (d*de) = d • movedRate v b e db de := by
  ext i
  fin_cases i <;> simp [movedRate] <;> ring

theorem mixed_rates_spaced {v : Gp} (h : v 3 = 1) (d db de : ℝ) :
    movedRate (d • v) (v 1) (v 4) (d*db) (d*de) =
      ![d*(v 0+db),0,d*(v 2-v 1*v 4),d,0,d*(v 5-de)] := by
  rw [movedRate_smul,mixed_rates h]
  ext i
  fin_cases i <;> simp

#print axioms movedRate_zero_gauge
#print axioms movedRate_smul
#print axioms mixed_rates_spaced
end PaperII.DChart
