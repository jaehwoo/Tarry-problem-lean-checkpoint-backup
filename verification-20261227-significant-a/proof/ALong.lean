import ARealized
import ALevelBound
import AEvent

/-! II947–974, original assigned significant-A coefficients. The normal
rank witness is selected independently of the terminal cutoff. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.AChart

open PaperI.GlobalChart PaperI.RegularSectionDifferential PaperI.ChartSelection
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic

theorem actual_long_a (hQE : PublishedRealSemialgebraicity)
    (T : Parameters 4) (r a b v : ℕ) (hr : 1 ≤ r) (ha : 1 ≤ a)
    (hfix : T.rank = ChartSelection.normalRank hQE 4 a ha) (hU : 0 ≤ T.width)
    (hcut : ∀ P : ℝ, 2 ≤ P → (P^b)⁻¹ ≤ (ChartSelection.margin 4 (P^T.rank))^4 / 4096)
    (hv : b ≤ v) : LongBound T r a b v := by
  obtain ⟨n,s,hn,hs⟩ := realized_bound T.grid (v+5*T.chartPower)
  let d := n + T.longPower + (2*T.chartPower+v)
  refine ⟨s,d,?_⟩
  intro κ ρ P δ τ β m F A q ℓ g S sub j e hP hres hH
  have hp : 1 ≤ P := by linarith
  have hpow (k : ℕ) (hk : k ≤ d) := (pow_le_pow_right₀ hp hk).trans hH
  have hn' : v ≤ n := by omega
  have hn'' : 5*T.chartPower ≤ n := by omega
  have hl := hpow T.longPower (by unfold d; omega)
  have hj := hpow (2*T.chartPower+v) (by unfold d; omega)
  apply hs hP (hpow n (by unfold d; omega))
  intro J hJ
  apply chart_path hres hP _ (hcut P hP) hv hr hU hn' hn'' hl hj hJ
  rw [hfix]
  exact (Classical.choose_spec (GlobalCoverage.normal_power hQE 4 a ha)).2 P hP

#print axioms actual_long_a
end PaperII.AChart

