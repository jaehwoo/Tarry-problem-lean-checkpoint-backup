import SXFromCharts
import SXSummation
import SXPrinted
import SXMargins
import SXWindows
import SXTVariants

/-! Paper II, regular sextic count (II1285–1301).
Both tail bounds use one prepared catalogue. The three published
inputs are explicit hypotheses of the theorem. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
namespace PaperII.SVChart

theorem sextic_regular_count
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (m r a : ℕ) (τ β : ℝ) (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a) :
    ∃ b₀ : ℕ, ∀ b ≥ b₀, ∃ v₀ : ℕ, ∀ v ≥ v₀,
      PreparedRegular m r a b v τ β ∧
      ∀ p : ℝ, 129 < p → p < 130 → RegularSummation m r a b v τ β p := by
  obtain ⟨b₀,hb⟩ := simultaneous exact_table PaperII.SRChart.exact_table
    hCAD hCell hQE m r a τ β hm hr ha
  refine ⟨b₀,?_⟩
  intro b h
  obtain ⟨v₀,hv⟩ := hb b h
  refine ⟨v₀,?_⟩
  intro v h'
  have ht := hv v h'
  exact ⟨prepared_regular ht,fun p hp hp' => regular_summation m r a b v τ β ht p hp hp'⟩

#print axioms sextic_regular_count
end PaperII.SVChart

