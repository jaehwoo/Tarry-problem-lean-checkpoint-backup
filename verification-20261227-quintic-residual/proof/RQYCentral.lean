import RQYCalibratedMinor
import RQYSMeshData
import RQYPhysicalBudget
import RQYCommonLevels
import RQYPowerChoice
import RQYSChart
import RQYTenActual

noncomputable section
open PaperII.RChart
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel rel_of_jet Span)
open PaperII.VChart (ScaledSlot)
open PaperII.RFChart (firstRate)
namespace PaperII.RYChart.Swap

open PaperI.SamplingScaling PaperII.RAChart
open scoped Classical

theorem actual_samples (hTable : PaperII.RChart.CorrectTable) :
    ∃ (k b₀ : ℕ), ∀ b ≥ b₀, ∃ β : ℝ, ∀ {P K C N H : ℝ} {J : CoefficientSpace 5},
    2 ≤ P → 1 ≤ H → 8 ≤ P^b → C+1 ≤ P^b →
    MeshData J H K N C (P^b) (P^k)⁻¹ →
    let B := P^b
    ∃ R V W, (1 ≤ R ∧ R ≤ B*H) ∧ (1 ≤ V ∧ V ≤ B*H) ∧
      (1 ≤ W ∧ W ≤ B*H) ∧ R*V ≤ B*H ∧ B^9 ≤ V*W/H ∧
      ∃ signs, PhysicalSamples P K β (B^24000) H R V W (N^10) J (commonLevels B H N signs) := by
  obtain ⟨k,d₀,_,h⟩ := calibrated_minor hTable
  obtain ⟨b₀,hb₀⟩ := pow_unbounded_of_one_lt d₀ (by norm_num : (1:ℝ) < 2)
  refine ⟨k,b₀,?_⟩
  intro b hb
  obtain ⟨β,hβ⟩ := y_alternative b
  refine ⟨β,?_⟩
  intro P K C N H J hP hH hB hC hm B
  have hd : d₀ ≤ B := hb₀.le.trans ((pow_le_pow_left₀ (by norm_num) hP b₀).trans
    (pow_le_pow_right₀ (by linarith) hb))
  obtain ⟨b',M,q,A,j,i,x,ψ,σ,f,I,e,hy⟩ := hm
  dsimp only at hy
  obtain ⟨_,ht,hR,hR',hV,hV',hW,hW',hu,hw,_,_,a,θ,m,ha,hk,d,T,X,Y,Z,_,_,_,_,hs,hτ,
    hT,_,hclose,hwin,h0,hbox⟩ := hy
  refine ⟨_,_,_,⟨hR,hR'⟩,⟨hV,hV'⟩,⟨hW,hW'⟩,(div_le_iff₀ (by linarith : 0 < H)).mp hu,hw,?_⟩
  let Q := gaugeRate A j i x (ψ 0) 1+(f 0 0+slotRate A j i x (ψ 0) 2)*gaugeRate A j i x (ψ 0) 3
  obtain ⟨s,he⟩ := level_tag H N Q ha ht.sign
  refine ⟨s,?_⟩
  rw [he]
  refine ⟨_,hwin,?_,h0,hbox⟩
  have hx := h P hP (f:=f) hH hW hW' hB hd ha hk hs hT hclose
  exact hβ P β hP le_rfl C _ T hT ht.initial (by rwa [add_comm]) hτ hx

#print axioms actual_samples
end PaperII.RYChart.Swap
end

/-! II1228–1273. Choose the comparison powers after the ordinary
threshold. The last product cutoff can now include all conditioning. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperI.ChartSelection PaperI.FittedRateErrorStage
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open PaperII.RFChart (chartPart)
open scoped Classical
namespace PaperII.RYChart.Swap
open PaperII.Quartic (budget_ge)
open Actual (Remainder direct_bound)


theorem interchange (hTable : PaperII.RChart.CorrectTable) (n f e : ℕ) (hn : 3 ≤ n) :
    ∃ l ≥ n*60, ∃ s : ℕ, ∀ {P H d U : ℝ} {r g : ℕ} {D : Five 5 → ℝ}
      {Y : Set (CoefficientSpace 5)}, 2 ≤ P → 1 ≤ H → 0 < d → d ≤ 1 →
      H ≤ P^e/d → 0 ≤ U → ComparisonBound 5 r (P^f) U D (P^g) → 5*g ≤ n →
      (∀ C B ε : ℝ, Powers (P^f) U (P^n) C B (P^l) ε →
        ∀ J ∈ Y, MeshData J H (P^f) (P^n) C B ε) →
      coefficientMeasure 5 Y ≤ ENNReal.ofReal ((Quartic.budget P d)^s * H^(-(73:ℝ))) := by
  obtain ⟨k,b₀,hk⟩ := actual_samples hTable
  obtain ⟨c,b,hb,h⟩ := power_choice n k b₀ hn
  let l := 12*b + 60*n
  obtain ⟨β,hβ⟩ := hk b hb
  obtain ⟨s,hs⟩ := physical_budget f β b (b*24000) e
  refine ⟨l,by unfold l;omega,s,?_⟩
  intro P H d U r g D Y hP hH hd hd' he hU hc hg hm
  have hp : 1 ≤ P := by linarith
  have hw := h l le_rfl P hP (one_le_pow₀ hp) hU hc hg
  have h10 : (P^n)^10 ≤ (P^b)^100 :=
    ((pow_le_pow_right₀ (one_le_pow₀ hp) (by decide : 10 ≤ 100)).trans hw.nb).trans
      (le_self_pow₀ (one_le_pow₀ hp) (by decide))
  exact hs (commonLevels (P^b) H (P^n)) Y hP (by positivity : 0 ≤ P^f)
    (by rw [Real.rpow_natCast]) hw.b8 le_rfl (by positivity) (pow_mul P b 24000).symm.le
    (by positivity) h10 hd hd' he hH (fun J hJ => hβ hP hH hw.b8 hw.cb (hm _ _ _ hw J hJ))

#print axioms interchange
end PaperII.RYChart.Swap
end

/-! II1228–1273. All assigned central long sections. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperI.ChartSelection PaperI.FittedRateErrorStage
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open PaperII.RFChart (chartPart)
open scoped Classical
namespace PaperII.RYChart.Swap
open PaperII.Quartic (budget_ge)
open Actual (Remainder direct_bound)


theorem central_long (hTable : PaperII.RChart.CorrectTable) (hQE : PublishedRealSemialgebraicity) (T : Parameters 5)
    (r a b v e₀ : ℕ) (hr : 1 ≤ r) (ha : 1 ≤ a)
    (hfix : T.rank = normalRank hQE 5 a ha)
    (hU : 0 ≤ T.width) (hcut : ∀ P : ℝ, 2 ≤ P → (P^b)⁻¹ ≤ (margin 5 (P^T.rank))^4 / 4096)
    (hv : b ≤ v) : OrdinaryLong T r a b v e₀ (fun _ _ _ _ _ => ∅) := by
  obtain ⟨n,hn,hs⟩ := direct_bound hTable T.grid (v+5*T.chartPower+3) e₀
  obtain ⟨l,hl₀,t,ht⟩ := interchange hTable n T.grid e₀ (by omega)
  obtain ⟨s,hs'⟩ := hs l hl₀
  let d := T.longPower + (2*T.chartPower+v)
  refine ⟨max s t+1,d,n,l,?_⟩
  intro κ ρ P δ τ β δ₁ m F A q ℓ g S sub j e hP hres hH hd hd' he Y
  have hp : 1 ≤ P := by linarith
  have hpow (k : ℕ) (hk : k ≤ d) := (pow_le_pow_right₀ hp hk).trans hH
  have hl := hpow T.longPower (by unfold d; omega)
  have hj := hpow (2*T.chartPower+v) (by unfold d; omega)
  have hnrm : ∀ Z : AugmentedState 5, AugmentedTranslationStopped (P^a) Z →
      (P^a)⁻¹ ≤ augmentedOrbitSingularValues 5 Z 4 →
      AugmentedTranslationStopped (P^T.rank) Z ∧
      (P^T.rank)⁻¹ ≤ normalOrbitSingularValues 5 Z 2 ∧
      (P^T.rank)⁻¹ ≤ augmentedOrbitSingularValues 5 Z 4 := by
    rw [hfix]
    exact (Classical.choose_spec (GlobalCoverage.normal_power hQE 5 a ha)).2 P hP
  have hh : 1 ≤ (2:ℝ)^e := one_le_pow₀ (by norm_num)
  have hY : ∀ J ∈ Y, ∃ p σ, Actual.Data ((2:ℝ)^e) (P^T.grid) (P^n) J p σ := by
    intro J hJ
    obtain ⟨p,σ,hp',hσ,hup,_,_,hsig,_,_,_,h5⟩ :=
      chart_path hres hP hnrm (hcut P hP) hv hr hU (by omega : v ≤ n) (by omega) hl hj hJ
    have hK : 1 ≤ P^T.rank := one_le_pow₀ hp
    have hsmall := margin_small 5 hK
    have ht := RAChart.terminal_accuracy (margin_pos 5 hK) hsmall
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
end PaperII.RYChart.Swap
end
