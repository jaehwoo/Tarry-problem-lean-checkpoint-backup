import YDirect
import YTenCatalogue

/-! II975–1028 and II1054–1059. The sole remainder consists of
coefficients for which every available calibrated central reference
requires the interchange. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperI.ChartSelection PaperI.FittedRateErrorStage
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open PaperII.FChart (chartPart)
open scoped Classical
namespace PaperII.YChart.Swap
open Actual (Remainder direct_bound)

theorem ordinary_long (hQE : PublishedRealSemialgebraicity) (T : Parameters 4)
    (r a b v e₀ : ℕ) (hr : 1 ≤ r) (ha : 1 ≤ a)
    (hfix : T.rank = normalRank hQE 4 a ha)
    (hU : 0 ≤ T.width) (hcut : ∀ P : ℝ, 2 ≤ P → (P^b)⁻¹ ≤ (margin 4 (P^T.rank))^4 / 4096)
    (hv : b ≤ v) : OrdinaryLong T r a b v e₀ Remainder := by
  obtain ⟨n,hn,hs⟩ := direct_bound T.grid (v+5*T.chartPower) e₀
  obtain ⟨s,hs'⟩ := hs (n*60) le_rfl
  let d := T.longPower + (2*T.chartPower+v)
  refine ⟨s,d,n,n*60,?_⟩
  intro κ ρ P δ τ β δ₁ m F A q ℓ g S sub j e hP hres hH hd hd' he Y
  have hp : 1 ≤ P := by linarith
  have hpow (k : ℕ) (hk : k ≤ d) := (pow_le_pow_right₀ hp hk).trans hH
  have hl := hpow T.longPower (by unfold d; omega)
  have hj := hpow (2*T.chartPower+v) (by unfold d; omega)
  have hnrm : ∀ Z : AugmentedState 4, AugmentedTranslationStopped (P^a) Z →
      (P^a)⁻¹ ≤ augmentedOrbitSingularValues 4 Z 4 →
      AugmentedTranslationStopped (P^T.rank) Z ∧
      (P^T.rank)⁻¹ ≤ normalOrbitSingularValues 4 Z 2 ∧
      (P^T.rank)⁻¹ ≤ augmentedOrbitSingularValues 4 Z 4 := by
    rw [hfix]
    exact (Classical.choose_spec (GlobalCoverage.normal_power hQE 4 a ha)).2 P hP
  apply hs' hP (one_le_pow₀ (by norm_num)) hd hd' he
  intro J hJ
  obtain ⟨p,σ,hp',hσ,hup,_,_,hsig,_,_,_,h5⟩ :=
    chart_path hres hP hnrm (hcut P hP) hv hr hU (by omega : v ≤ n) (by omega) hl hj hJ
  have hK : 1 ≤ P^T.rank := one_le_pow₀ hp
  have hsmall := margin_small 4 hK
  have ht := AChart.terminal_accuracy (margin_pos 4 hK) hsmall
    (by positivity) (hcut P hP)
  obtain ⟨_,h1,_,h2,_⟩ := ht
  exact ⟨p,σ,hp',hσ,hup,hsig,by linarith only [h5,hsmall,h1,h2]⟩

theorem actual_catalogue
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (m r a : ℕ) (τ β : ℝ) (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a) :
    OrdinaryCatalogue Remainder hQE m r a ha τ β :=
  ordinary_catalogue Remainder hCAD hCell hQE m r a τ β hm hr ha
    (fun T b v e₀ => ordinary_long hQE T r a b v e₀ hr ha)
#print axioms ordinary_long
#print axioms actual_catalogue
end PaperII.YChart.Swap

