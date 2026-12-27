import ALong
import AFinalCatalogue
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.AChart

open PaperI.GlobalChart PaperI.RegularSectionDifferential PaperI.ChartSelection
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic

theorem actual_bound_catalogue
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (m r a : ℕ) (τ β : ℝ) (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a) :
    BoundCatalogue m r a τ β :=
  bound_catalogue hCAD hCell hQE m r a τ β hm hr ha
    (fun T b v => actual_long_a hQE T r a b v hr ha)

#print axioms actual_bound_catalogue
end PaperII.AChart


