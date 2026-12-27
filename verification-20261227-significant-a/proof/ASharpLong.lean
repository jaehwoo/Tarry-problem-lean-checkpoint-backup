import AYReuseCatalogue
import AYReusePath
import ASharpRealized

/-! Use the original significant-A paths from the extended roster,
without changing the assignment used for Ty. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperI.ChartSelection
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic PaperII.DChart
open PaperII.FChart (chartPart)
open scoped Classical
namespace PaperII.YChart.Reuse

def SharpBound (T : Parameters 4) (r a b v : ℕ) : Prop :=
  ∃ s d : ℕ, ∀ {κ ρ : Type} {P δ τ β : ℝ} {m : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}
    (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (S : Set (CoefficientSpace 4)) (sub : CoefficientSpace 4 → κ → Prop) (j : κ) (e : ℕ),
    2 ≤ P → Result T (jointAgenda 4) r m a b v 24 τ β P δ F A → P^d ≤ (2:ℝ)^e →
      coefficientMeasure 4 (chartPart A q ℓ g S sub j e .A) ≤
        ENNReal.ofReal (P^s * ((2:ℝ)^e)^(-(46:ℝ)))

theorem long_bound_sharp (hQE : PublishedRealSemialgebraicity) (T : Parameters 4)
    (r a b v : ℕ) (hr : 1 ≤ r) (ha : 1 ≤ a) (hfix : T.rank = normalRank hQE 4 a ha)
    (hU : 0 ≤ T.width) (hcut : ∀ P : ℝ, 2 ≤ P → (P^b)⁻¹ ≤ (margin 4 (P^T.rank))^4 / 4096)
    (hv : b ≤ v) : SharpBound T r a b v := by
  obtain ⟨n,s,hn,hs⟩ := PaperII.AChart.sharp_realized T.grid (v+5*T.chartPower)
  let d := n + T.longPower + (2*T.chartPower+v)
  refine ⟨s,d,?_⟩
  intro κ ρ P δ τ β m F A q ℓ g S sub j e hP hres hH
  have hp : 1 ≤ P := by linarith
  have hpow (k : ℕ) (hk : k ≤ d) := (pow_le_pow_right₀ hp hk).trans hH
  have hl := hpow T.longPower (by unfold d; omega)
  have hj := hpow (2*T.chartPower+v) (by unfold d; omega)
  have hnrm : ∀ Y : AugmentedState 4, AugmentedTranslationStopped (P^a) Y →
      (P^a)⁻¹ ≤ augmentedOrbitSingularValues 4 Y 4 →
      AugmentedTranslationStopped (P^T.rank) Y ∧
      (P^T.rank)⁻¹ ≤ normalOrbitSingularValues 4 Y 2 ∧
      (P^T.rank)⁻¹ ≤ augmentedOrbitSingularValues 4 Y 4 := by
    rw [hfix]
    exact (Classical.choose_spec (GlobalCoverage.normal_power hQE 4 a ha)).2 P hP
  apply hs hP (hpow n (by unfold d; omega))
  intro J hJ
  exact chart_path hres hP hnrm (hcut P hP) hv hr hU (by omega : v ≤ n) (by omega) hl hj hJ

#print axioms long_bound_sharp
end PaperII.YChart.Reuse

