import YInterchange
/-! II975–1054. All assigned central long sections. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperI.ChartSelection PaperI.FittedRateErrorStage
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open PaperII.FChart (chartPart)
open scoped Classical
namespace PaperII.YChart.Swap
open PaperII.Quartic (budget_ge)
open Actual (Remainder direct_bound)


theorem central_long (hQE : PublishedRealSemialgebraicity) (T : Parameters 4)
    (r a b v e₀ : ℕ) (hr : 1 ≤ r) (ha : 1 ≤ a)
    (hfix : T.rank = normalRank hQE 4 a ha)
    (hU : 0 ≤ T.width) (hcut : ∀ P : ℝ, 2 ≤ P → (P^b)⁻¹ ≤ (margin 4 (P^T.rank))^4 / 4096)
    (hv : b ≤ v) : OrdinaryLong T r a b v e₀ (fun _ _ _ _ _ => ∅) := by
  obtain ⟨n,hn,hs⟩ := direct_bound T.grid (v+5*T.chartPower+3) e₀
  obtain ⟨l,hl₀,t,ht⟩ := interchange n T.grid e₀ (by omega)
  obtain ⟨s,hs'⟩ := hs l hl₀
  let d := T.longPower + (2*T.chartPower+v)
  refine ⟨max s t+1,d,n,l,?_⟩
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
  have hh : 1 ≤ (2:ℝ)^e := one_le_pow₀ (by norm_num)
  have hY : ∀ J ∈ Y, ∃ p σ, Actual.Data ((2:ℝ)^e) (P^T.grid) (P^n) J p σ := by
    intro J hJ
    obtain ⟨p,σ,hp',hσ,hup,_,_,hsig,_,_,_,h5⟩ :=
      chart_path hres hP hnrm (hcut P hP) hv hr hU (by omega : v ≤ n) (by omega) hl hj hJ
    have hK : 1 ≤ P^T.rank := one_le_pow₀ hp
    have hsmall := margin_small 4 hK
    have ht := AChart.terminal_accuracy (margin_pos 4 hK) hsmall
      (by positivity) (hcut P hP)
    obtain ⟨_,h1,_,h2,_⟩ := ht
    exact ⟨p,σ,hp',hσ,hup,hsig,by linarith only [h5,hsmall,h1,h2]⟩
  have h₁ := hs' hP hh hd hd' he hY
  have h₂ := ht (Y:=Remainder Y ((2:ℝ)^e) (P^T.grid) (P^n) (P^l))
    hP hh hd hd' he hU hres.compare (by omega) (fun _ _ _ hw J hJ =>
      chart_mesh hres hP hnrm (hcut P hP) hv hr hU (by omega) (by omega) hl hj hw hJ)
  rw [MeasureTheory.measure_empty,add_zero]
  have hQ := budget_ge hP hd hd'
  exact h₁.trans ((add_le_add le_rfl h₂).trans
    (pay_two (hP.trans hQ) le_rfl hh (le_max_left s t) (le_max_right s t)))

#print axioms central_long
end PaperII.YChart.Swap
