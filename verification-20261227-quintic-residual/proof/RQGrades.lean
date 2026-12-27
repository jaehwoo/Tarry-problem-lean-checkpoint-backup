import RQData

/-! II1194–1204. Input and selected output multiplicities for the four
grade transfers. The value b is either 0 or 1. -/
namespace PaperII.RChart
open PaperI

def gradeCount (a : Fin 3) (b : ℕ) (f : Fin 55 → MonomialIndex 5) (j : Fin 6) : ℕ :=
  (Finset.univ.filter fun i => ((f i).val 0).val*b + ((f i).val a).val = j.val).card

theorem mf_counts :
    gradeCount 1 1 VChart.inputIndex = ![5,10,12,12,10,6] ∧
    gradeCount 1 1 (fun i => (literalRows .Mf i).2) = ![5,10,12,12,10,6] := by
  constructor <;> decide +kernel

#print axioms mf_counts

theorem me_counts :
    gradeCount 2 1 VChart.inputIndex = ![5,10,12,12,10,6] ∧
    gradeCount 2 1 (fun i => (literalRows .Me i).2) = ![5,10,12,12,10,6] := by
  constructor <;> decide +kernel

#print axioms me_counts

theorem pf_counts :
    gradeCount 1 0 VChart.inputIndex = ![20,15,10,6,3,1] ∧
    gradeCount 1 0 (fun i => (literalRows .Pf i).2) = ![20,15,10,6,3,1] := by
  constructor <;> decide +kernel

#print axioms pf_counts

theorem pa_counts :
    gradeCount 2 0 VChart.inputIndex = ![20,15,10,6,3,1] ∧
    gradeCount 2 0 (fun i => (literalRows .Pa i).2) = ![20,15,10,6,3,1] := by
  constructor <;> decide +kernel

#print axioms pa_counts
end PaperII.RChart
