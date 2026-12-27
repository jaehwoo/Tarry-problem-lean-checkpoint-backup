import RUComplete
import RWComplete

/-! Paper II, II1425–1439 and II1560–1562. Take the two preparatory
thresholds before either exponent is chosen. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
namespace PaperII

theorem regular_count_78
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (m r a : ℕ) (τ β : ℝ) (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a) :
    ∃ b₀ : ℕ, ∀ b ≥ b₀, ∃ v₀ : ℕ, ∀ v ≥ v₀,
      UVChart.PreparedRegular m r a b v τ β ∧
      WVChart.PreparedRegular m r a b v τ β ∧
      (∀ p : ℝ, 213 < p → p < 214 → UVChart.RegularSummation m r a b v τ β p) ∧
      (∀ p : ℝ, 333 < p → p < 334 → WVChart.RegularSummation m r a b v τ β p) := by
  obtain ⟨b₇,h₇⟩ := UVChart.regular_count_7 hCAD hCell hQE m r a τ β hm hr ha
  obtain ⟨b₈,h₈⟩ := WVChart.regular_count_8 hCAD hCell hQE m r a τ β hm hr ha
  refine ⟨max b₇ b₈, ?_⟩
  intro b hb
  obtain ⟨v₇,g₇⟩ := h₇ b ((le_max_left _ _).trans hb)
  obtain ⟨v₈,g₈⟩ := h₈ b ((le_max_right _ _).trans hb)
  refine ⟨max v₇ v₈, ?_⟩
  intro v hv
  obtain ⟨A,B⟩ := g₇ v ((le_max_left _ _).trans hv)
  obtain ⟨C,D⟩ := g₈ v ((le_max_right _ _).trans hv)
  exact ⟨A,C,B,D⟩

#print axioms regular_count_78
end PaperII
