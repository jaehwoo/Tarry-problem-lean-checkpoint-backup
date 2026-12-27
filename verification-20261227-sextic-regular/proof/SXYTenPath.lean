import SXAYExtract
import SXYSAssigned
import SXFResidual

/-! II1372–1376. The lower test is applied to the same corrected
representative as the reference in the signed path estimate. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularArcExpressions
open PaperI.RegularOriginalReadout PaperI.ChartSelection

namespace PaperII.SYChart.Swap
variable {P δ τ β : ℝ} {T : Parameters 6} {r m a d v γ n : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

theorem assigned_path (hres : Result T (jointAgenda 6) r m a d v γ τ β P δ F A)
    (hP : 2 ≤ P)
    (hnrm : ∀ S : AugmentedState 6, AugmentedTranslationStopped (P^a) S →
      (P^a)⁻¹ ≤ augmentedOrbitSingularValues 6 S 4 →
      AugmentedTranslationStopped (P^T.rank) S ∧
      (P^T.rank)⁻¹ ≤ normalOrbitSingularValues 6 S 2 ∧
      (P^T.rank)⁻¹ ≤ augmentedOrbitSingularValues 6 S 4)
    (hcut : (P^d)⁻¹ ≤ (margin 6 (P^T.rank))^4/4096) (hv : d ≤ v)
    (b : Five 6) (hb : b.1 = .Ty) (l : (F b).Labels) (S : AugmentedState 6) (z : Gp)
    (hx : input S z ∈ A.receive ⟨.inr b,l⟩) (e : ℕ)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e)
    (hH : P^T.longPower ≤ (2:ℝ)^e) (hr : 1 ≤ r)
    (hjet : P^(2*T.chartPower+v) ≤ (2:ℝ)^e) (hn : v ≤ n)
    (hU : 0 ≤ T.width) (hbnd : 5*T.chartPower ≤ n) :
    ∃ (p : Gp) (σ : ℝ), PathInput ((2:ℝ)^e) (P^T.grid) (P^n) p σ
      (originalUpperCoefficientPullback S.1 z) ∧ σ*σ = 1 ∧
      (∀ i, |p i| ≤ P^n) ∧ p 2 = 0 ∧ p 4 = 1 ∧
      1 ≤ P^n * |p 1| ∧ margin 6 (P^T.rank)/4 ≤ |p 1| ∧
      |p 0| ≤ margin 6 (P^T.rank)/2 ∧ |p 3| ≤ 2*(P^d)⁻¹ ∧ |p 5| ≤ 2*(P^d)⁻¹ := by
  have hp : 1 ≤ P := by linarith
  have hK : 1 ≤ P^T.grid := one_le_pow₀ hp
  have hb4 : b.1.index = 4 := by rw [hb]; rfl
  have hB : (P^T.chartPower)^5 ≤ P^n := by
    rw [← pow_mul,Nat.mul_comm]
    exact pow_le_pow_right₀ hp hbnd
  obtain ⟨σ,f,ψ,ht,hs,hu,hu',_⟩ := actual_y_jet_slot A S z b l e m hK hb4
    (hres.roster b).1 hx he
  obtain ⟨hpath,ha⟩ := hs.toY.path_input ht hb4 hr hK hU hres.compare hB
  refine ⟨_,σ,hpath,ht.sign,ha,rfl,rfl,?_⟩
  obtain ⟨_,_,_,u,_,_,_,_,_,_,_,_,h0,hψ0,_⟩ := hs
  have hs0 := hψ0.trans (congrArg (fun y => originalUpperAffineComp z y l.2.1.1)
    (h0.symm.trans hu'))
  exact original_significant hres hP hnrm hcut hv b hb l (input S z) hx e he hH
    hr hjet hn hu hs0

#print axioms assigned_path

open PaperII.SVChart (representative_pullback)
open PaperII.SFChart (chartPart)
open PaperI.FollowLabel
open scoped Classical
variable {κ ρ : Type}

theorem chart_path (hres : Result T (jointAgenda 6) r m a d v γ τ β P δ F A)
    (hP : 2 ≤ P)
    (hnrm : ∀ S : AugmentedState 6, AugmentedTranslationStopped (P^a) S →
      (P^a)⁻¹ ≤ augmentedOrbitSingularValues 6 S 4 →
      AugmentedTranslationStopped (P^T.rank) S ∧
      (P^T.rank)⁻¹ ≤ normalOrbitSingularValues 6 S 2 ∧
      (P^T.rank)⁻¹ ≤ augmentedOrbitSingularValues 6 S 4)
    (hcut : (P^d)⁻¹ ≤ (margin 6 (P^T.rank))^4/4096) (hv : d ≤ v)
    (hr : 1 ≤ r) (hU : 0 ≤ T.width) (hn : v ≤ n)
    (hbnd : 5*T.chartPower ≤ n)
    {q : κ → ρ} {ℓ : ρ → Fin 3 → ℝ} {g : κ → Gp} {S : Set (CoefficientSpace 6)}
    {sub : CoefficientSpace 6 → κ → Prop} {j : κ} {e : ℕ}
    (hH : P^T.longPower ≤ (2:ℝ)^e) (hjet : P^(2*T.chartPower+v) ≤ (2:ℝ)^e)
    {J : CoefficientSpace 6} (hz : J ∈ chartPart A q ℓ g S sub j e .Ty) :
    ∃ (p : Gp) (σ : ℝ), PathInput ((2:ℝ)^e) (P^T.grid) (P^n) p σ J ∧
      σ*σ = 1 ∧ (∀ i, |p i| ≤ P^n) ∧ p 2 = 0 ∧ p 4 = 1 ∧
      1 ≤ P^n * |p 1| ∧ margin 6 (P^T.rank)/4 ≤ |p 1| ∧
      |p 0| ≤ margin 6 (P^T.rank)/2 ∧ |p 3| ≤ 2*(P^d)⁻¹ ∧ |p 5| ≤ 2*(P^d)⁻¹ := by
  obtain ⟨Y,⟨_,⟨_,z,hz,hx'⟩,⟨_,t,l⟩,⟨_,hx⟩,he⟩,rfl⟩ := hz
  have hm := ((A.unique _).mp (A.legal _ _ hx').1).unique (A.valid_mode t l _ hx) hx'
  subst t
  have h := assigned_path hres hP hnrm hcut hv z hz l (FollowLabel.diagonalState (ℓ (q j)) Y)
    (g j) hx e he hH hr hjet hn hU hbnd
  rw [representative_pullback] at h
  exact h

#print axioms chart_path

end PaperII.SYChart.Swap

