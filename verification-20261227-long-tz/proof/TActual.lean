import TUnion
import TFinalCatalogue

/-! II883–945. The geometric input is obtained from each original
assigned section. The long threshold and the exponent of P precede
the scale, the assignment, the bin, and the coefficient restriction. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (diagonalState RightMove common_left_minor moved_gram Rel)
namespace PaperII.FChart

open PaperI.GlobalChart PaperI.RegularSectionDifferential PaperI.ChartSelection
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic PaperII.DChart

theorem actual_long_tz (T : Parameters 4) (r a v : ℕ)
    (hr : 1 ≤ r) (hrank : a ≤ T.rank) (hU : 0 ≤ T.width)
    (hacc : ∀ P : ℝ, 2 ≤ P → (P^v)⁻¹ ≤ ChartSelection.margin 4 (P^a) / 8) :
    LongBound T r a v := by
  obtain ⟨n,s,hn,hs⟩ := realized_bound T.grid (v+5*T.chartPower)
  let d := n + T.longPower + (2*T.chartPower+v)
  refine ⟨s,d,?_⟩
  intro κ ρ P δ τ β m b F A q ℓ g S sub j e hP hres hH
  have hp : 1 ≤ P := by linarith
  have hpow (k : ℕ) (hk : k ≤ d) := (pow_le_pow_right₀ hp hk).trans hH
  have hn' : v+T.chartPower ≤ n := by omega
  have hn'' : 5*T.chartPower ≤ n := by omega
  have hl := hpow T.longPower (by unfold d; omega)
  have hj := hpow (2*T.chartPower+v) (by unfold d; omega)
  apply hs hP (hpow n (by unfold d; omega))
  intro J hJ
  exact chart_path hres hP hrank (hacc P hP) hr hU hn' hn'' hl hj hJ

theorem actual_bound_catalogue
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (m r a b : ℕ) (τ β : ℝ) (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a) :
    BoundCatalogue m r a b τ β :=
  bound_catalogue hCAD hCell hQE m r a b τ β hm hr ha
    (fun T v => actual_long_tz T r a v hr)

#print axioms actual_long_tz
#print axioms actual_bound_catalogue
end PaperII.FChart

