import HXComparable
import HXSimultaneous
import HXVTable
import HXRTable
import HXExact

/-! Paper II, regular degree-ten count (II1592–1633).
Both tail bounds use one prepared catalogue. The three published
inputs are explicit hypotheses of the theorem. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
namespace PaperII.XVChart

theorem regular_count_10
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (m r a : ℕ) (τ β : ℝ) (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a) :
    ∃ b₀ : ℕ, ∀ b ≥ b₀, ∃ v₀ : ℕ, ∀ v ≥ v₀,
      PreparedRegular m r a b v τ β ∧
      ∀ p : ℝ, 718 < p → p < 719 → RegularSummation m r a b v τ β p := by
  obtain ⟨b₀,hb⟩ := simultaneous (exact_table Finite10.complete_minor) PaperII.XRChart.exact_table
    hCAD hCell hQE m r a τ β hm hr ha
  refine ⟨b₀,?_⟩
  intro b h
  obtain ⟨v₀,hv⟩ := hb b h
  refine ⟨v₀,?_⟩
  intro v h'
  have ht := hv v h'
  exact ⟨prepared_regular ht,fun p hp hp' => regular_summation m r a b v τ β ht p hp hp'⟩

#print axioms regular_count_10

/-- II1595–1604, the k = 10 component only. The full-dimensional tail
in ComparableRegular holds on each prepared physical catalogue, with
one assignment for all two-sided length intervals. -/
theorem degree10_regular_estimate
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (m r a : ℕ) (τ β : ℝ) (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a) :
    dimension 10 = 285 ∧ chi 10 + 2 < 819 ∧
    ∃ b₀ : ℕ, ∀ b ≥ b₀, ∃ v₀ : ℕ, ∀ v ≥ v₀,
      ComparableRegular m r a b v τ β := by
  refine ⟨by decide, Finite10.strict_budget, ?_⟩
  obtain ⟨b₀,hb⟩ := regular_count_10 hCAD hCell hQE m r a τ β hm hr ha
  refine ⟨b₀,?_⟩
  intro b h
  obtain ⟨v₀,hv⟩ := hb b h
  exact ⟨v₀, fun v hv' => comparable_regular (hv v hv').1⟩

#print axioms degree10_regular_estimate
end PaperII.XVChart
end
