import VChecks
import VFrames
import VNetApplication

noncomputable section
namespace PaperII.VChart

theorem table : Table := exact_table

theorem uniform_stability : ∃ K : ℕ, Stable K := stable_of_table table

#print axioms table
#print axioms uniform_stability
end PaperII.VChart
