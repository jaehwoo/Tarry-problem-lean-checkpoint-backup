import VAllocatedTail
import VFixedShape

/-! II1092–1101. Combining the fixed-anchor estimate for the actual
assignment with the curve incidence argument. The choice of preparation
precedes all shapes and all prescribed sequences. -/
noncomputable section
open PaperI PaperI.GlobalChart PaperI.OriginalNets PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.CurveSection
open scoped Classical ENNReal
namespace PaperII.VChart

theorem actual_estimate : AnchorEstimate := by
  intro T hU r m a b v τ β hr
  exact allocated_tail T hU r m a b v hr τ β

#print axioms actual_estimate

theorem regular_d_allocated_moment
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (m r a b v : ℕ) (τ β : ℝ)
    (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a)
    (p η : ℝ) (hp : 73 < p) (hη : 0 < η) (hq : (1+η)*(p-1) < 89) :
    FixedShape m r a b v τ β p :=
  fixed_shape actual_estimate hCAD hCell hQE m r a b v τ β hm hr ha p η hp hη hq

#print axioms regular_d_allocated_moment
end PaperII.VChart
