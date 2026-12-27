import SXTExtract
import SXTSignificant

/-! II1362–1366, II1388–1392. The lower test is applied to the same corrected
representative as the reference in the signed path estimate. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularArcExpressions
open PaperI.RegularOriginalReadout PaperI.ChartSelection

namespace PaperII.SFChart
open PaperII.FChart (RefRates jointAgenda)
variable {P δ τ β : ℝ} {T : Parameters 6} {r m a d v γ n : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

theorem assigned_path (hres : Result T (jointAgenda 6) r m a d v γ τ β P δ F A)
    (hP : 2 ≤ P) (hrank : a ≤ T.rank) (hacc : (P^v)⁻¹ ≤ margin 6 (P^a) / 8)
    (b : Five 6) (hb : b.1 = .Tz) (l : (F b).Labels) (S : AugmentedState 6) (z : Gp)
    (hx : input S z ∈ A.receive ⟨.inr b,l⟩) (e : ℕ)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e)
    (hH : P^T.longPower ≤ (2:ℝ)^e) (hr : 1 ≤ r)
    (hjet : P^(2*T.chartPower+v) ≤ (2:ℝ)^e) (hn : v+T.chartPower ≤ n)
    (hU : 0 ≤ T.width) (hbnd : 5*T.chartPower ≤ n) :
    ∃ (p : RefRates) (σ : ℝ), PathInput ((2:ℝ)^e) (P^T.grid) (P^n) p σ
      (originalUpperCoefficientPullback S.1 z) ∧ σ*σ = 1 ∧
      |p.a| ≤ P^n ∧ |p.c| ≤ P^n ∧ |p.d| ≤ P^n ∧
      (1 ≤ P^n*|p.a| ∨ 1 ≤ P^n*|p.c|) := by
  have hp : 1 ≤ P := by linarith
  have hK : 1 ≤ P^T.grid := one_le_pow₀ hp
  have hb5 : b.1.index = 5 := by rw [hb]; rfl
  have hB : (P^T.chartPower)^5 ≤ P^n := by
    rw [← pow_mul,Nat.mul_comm]
    exact pow_le_pow_right₀ hp hbnd
  obtain ⟨σ,f,ψ,ht,hs,hu,hu',_⟩ := actual_f_jet_slot A S z b l e m hK hb5
    (hres.roster b).1 hx he
  obtain ⟨hpath,ha,hc,hd⟩ := hs.path_input ht hb5 hr hK hU hres.compare hB
  refine ⟨_,σ,hpath,ht.sign,ha,hc,hd,?_⟩
  obtain ⟨_,_,_,u,_,_,_,_,_,_,_,_,h0,hψ0,_⟩ := hs
  have hs0 := hψ0.trans (congrArg (fun y => originalUpperAffineComp z y l.2.1.1)
    (h0.symm.trans hu'))
  exact (original_significant hres hP hrank hacc b hb l (input S z) hx e he hH
    hr hjet hn hu hs0).1

#print axioms assigned_path
end PaperII.SFChart
