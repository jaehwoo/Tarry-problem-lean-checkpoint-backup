import YSMeshApply
import YTenPath
import YBAnchor
import YPowers

/-! II1030–1054. The universal condition in the ordinary remainder
applies to the actual signed path from the ten-entry preparation. -/
noncomputable section
open PaperI.FittedRateErrorStage
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularArcExpressions
open PaperI.RegularOriginalReadout PaperI.ChartSelection

namespace PaperII.YChart.Swap
variable {P δ τ β : ℝ} {T : Parameters 4} {r m a d v γ n : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

open Actual (width Data Remainder)
variable {C B L ε : ℝ}

def Uncovered (H K N L : ℝ) (J : CoefficientSpace 4) :=
  ∀ p σ, Data H K N J p σ → width H (p 0)*width H (p 3) < N^20*H ∧
      L*H ≤ width H (p 3)*width H (p 5)

theorem assigned_mesh (hres : Result T (jointAgenda 4) r m a d v γ τ β P δ F A)
    (hP : 2 ≤ P)
    (hnrm : ∀ S : AugmentedState 4, AugmentedTranslationStopped (P^a) S →
      (P^a)⁻¹ ≤ augmentedOrbitSingularValues 4 S 4 →
      AugmentedTranslationStopped (P^T.rank) S ∧
      (P^T.rank)⁻¹ ≤ normalOrbitSingularValues 4 S 2 ∧
      (P^T.rank)⁻¹ ≤ augmentedOrbitSingularValues 4 S 4)
    (hcut : (P^d)⁻¹ ≤ (margin 4 (P^T.rank))^4/4096) (hv : d ≤ v)
    (b : Five 4) (hb : b.1 = .Ty) (l : (F b).Labels) (S : AugmentedState 4) (z : Gp)
    (hx : input S z ∈ A.receive ⟨.inr b,l⟩) (e : ℕ)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e)
    (hH : P^T.longPower ≤ (2:ℝ)^e) (hr : 1 ≤ r)
    (hjet : P^(2*T.chartPower+v) ≤ (2:ℝ)^e) (hn : v ≤ n)
    (hU : 0 ≤ T.width) (hbnd : 5*T.chartPower ≤ n)
    (hw : Powers (P^T.grid) T.width (P^n) C B L ε) :
    let J := originalUpperCoefficientPullback S.1 z
    Uncovered ((2:ℝ)^e) (P^T.grid) (P^n) L J →
    MeshData J ((2:ℝ)^e) (P^T.grid) (P^n) C B ε := by
  intro J hrem
  have hp : 1 ≤ P := by linarith
  have hK : 1 ≤ P^T.grid := one_le_pow₀ hp
  have hb4 : b.1.index = 4 := by rw [hb]; rfl
  have hB : (P^T.chartPower)^5 ≤ P^n := by
    rw [← pow_mul,Nat.mul_comm]
    exact pow_le_pow_right₀ hp hbnd
  have huN : T.width ≤ P^n :=
    (show T.width ≤ P^T.chartPower by linarith only [hres.compare.comparison,
      show 1 ≤ P^T.chartPower from one_le_pow₀ hp]).trans (pow_le_pow_right₀ hp (by omega))
  obtain ⟨σ,f,ψ,ht,hs,hu,hu',_⟩ := actual_y_jet_slot A S z b l e m hK hb4
    (hres.roster b).1 hx he
  obtain ⟨hpath,ha⟩ := hs.toY.path_input ht hb4 hr hK hU hres.compare hB
  have hslot := hs
  obtain ⟨_,_,_,u,_,_,_,_,_,_,_,_,h0,hψ0,_⟩ := hs
  have hs0 := hψ0.trans (congrArg (fun y => originalUpperAffineComp z y l.2.1.1)
    (h0.symm.trans hu'))
  have hz : |f 0 0| ≤ 1/2 := (norm_le_pi_norm (f 0) 0).trans ht.initial
  obtain ⟨hQ,_,hQ'⟩ := primary_slope hz hres hP hnrm hcut hv b hb l
    (input S z) hx e he hH hn hu hs0
  obtain ⟨hsig,_,_,_,h5⟩ := original_significant hres hP hnrm hcut hv b hb l
    (input S z) hx e he hH hr hjet hn hu hs0
  have hK' : 1 ≤ P^T.rank := one_le_pow₀ hp
  have hsmall := margin_small 4 hK'
  obtain ⟨_,h1,_,h2,_⟩ := PaperII.AChart.terminal_accuracy (margin_pos 4 hK') hsmall
    (by positivity) hcut
  obtain ⟨hρ,hσ⟩ := hrem _ σ ⟨hpath,ht.sign,ha,hsig,h5.trans (by linarith only [hsmall,h1,h2])⟩
  exact hslot.mesh_data ht hb4 hr (hw.cond b) hres.compare hB huN hw.pos hw.unit
    hw.small hw.n8 hw.nc hw.nb hw.bl ha hsig hQ hQ' hρ hσ

#print axioms assigned_mesh

open PaperII.DChart (representative_pullback)
open PaperII.FChart (chartPart)
open PaperI.FollowLabel
open scoped Classical
variable {κ ρ : Type}

theorem chart_mesh (hres : Result T (jointAgenda 4) r m a d v γ τ β P δ F A)
    (hP : 2 ≤ P)
    (hnrm : ∀ S : AugmentedState 4, AugmentedTranslationStopped (P^a) S →
      (P^a)⁻¹ ≤ augmentedOrbitSingularValues 4 S 4 →
      AugmentedTranslationStopped (P^T.rank) S ∧
      (P^T.rank)⁻¹ ≤ normalOrbitSingularValues 4 S 2 ∧
      (P^T.rank)⁻¹ ≤ augmentedOrbitSingularValues 4 S 4)
    (hcut : (P^d)⁻¹ ≤ (margin 4 (P^T.rank))^4/4096) (hv : d ≤ v)
    (hr : 1 ≤ r) (hU : 0 ≤ T.width) (hn : v ≤ n)
    (hbnd : 5*T.chartPower ≤ n)
    {q : κ → ρ} {ℓ : ρ → Fin 3 → ℝ} {g : κ → Gp} {S : Set (CoefficientSpace 4)}
    {sub : CoefficientSpace 4 → κ → Prop} {j : κ} {e : ℕ}
    (hH : P^T.longPower ≤ (2:ℝ)^e) (hjet : P^(2*T.chartPower+v) ≤ (2:ℝ)^e)
    (hw : Powers (P^T.grid) T.width (P^n) C B L ε)
    {J : CoefficientSpace 4}
    (hz : J ∈ Remainder (chartPart A q ℓ g S sub j e .Ty) ((2:ℝ)^e)
      (P^T.grid) (P^n) L) :
    MeshData J ((2:ℝ)^e) (P^T.grid) (P^n) C B ε := by
  obtain ⟨hz,_,hrm⟩ := hz
  obtain ⟨Y,⟨_,⟨_,z,hz,hx'⟩,⟨_,t,l⟩,⟨_,hx⟩,he⟩,rfl⟩ := hz
  have hm := ((A.unique _).mp (A.legal _ _ hx').1).unique (A.valid_mode t l _ hx) hx'
  subst t
  have h := assigned_mesh hres hP hnrm hcut hv z hz l (FollowLabel.diagonalState (ℓ (q j)) Y)
    (g j) hx e he hH hr hjet hn hU hbnd hw
  rw [representative_pullback] at h
  exact h hrm

#print axioms chart_mesh
end PaperII.YChart.Swap

