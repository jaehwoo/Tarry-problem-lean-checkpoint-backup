import RQTUnion
import RQMargins
import RQTCatalogue

/-! II1206–1226. The geometric input is obtained from each original
assigned section. The long threshold and the exponent of P precede
the scale, the assignment, the bin, and the coefficient restriction. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.RChart
open PaperII.FChart (jointAgenda)
namespace PaperII.RFChart

open PaperI.GlobalChart PaperI.RegularSectionDifferential PaperI.ChartSelection
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic

def LongBound (T : Parameters 5) (r a v : ℕ) : Prop :=
  ∃ s d : ℕ, ∀ {κ ρ : Type} {P δ τ β : ℝ} {m b : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}
    (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (S : Set (CoefficientSpace 5)) (sub : CoefficientSpace 5 → κ → Prop) (j : κ) (e : ℕ),
    2 ≤ P → Result T (jointAgenda 5) r m a b v 24 τ β P δ F A → P^d ≤ (2:ℝ)^e →
      coefficientMeasure 5 (chartPart A q ℓ g S sub j e .Tz) ≤
        ENNReal.ofReal (P^s * ((2:ℝ)^e)^(-(73:ℝ)))

theorem realized_bound (f n₀ : ℕ) :
    ∃ n s : ℕ, n₀ ≤ n ∧ ∀ {P H : ℝ} {Y : Set (CoefficientSpace 5)},
      2 ≤ P → P^n ≤ H → (∀ J ∈ Y, ∃ p σ, Realized H (P^f) (P^n) p σ J) →
      coefficientMeasure 5 Y ≤ ENNReal.ofReal (P^s * H^(-(73:ℝ))) := by
  exact realized_bound_of_margins margins f n₀

theorem actual_long_tz (T : Parameters 5) (r a v : ℕ)
    (hr : 1 ≤ r) (hrank : a ≤ T.rank) (hU : 0 ≤ T.width)
    (hacc : ∀ P : ℝ, 2 ≤ P → (P^v)⁻¹ ≤ ChartSelection.margin 5 (P^a) / 8) :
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

#print axioms realized_bound
#print axioms actual_long_tz
end PaperII.RFChart
