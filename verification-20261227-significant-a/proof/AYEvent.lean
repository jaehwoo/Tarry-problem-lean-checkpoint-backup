import AYAssigned
import FResidual

/-! The original RQ event with the enlarged list of prepared entries.
Uniqueness identifies the mode supplied by chart membership with the
mode of the assigned piece at the specified level. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperI.ChartSelection
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open PaperII.DChart (representative_pullback)
open PaperII.FChart (chartPart)
open RegularIntervalPreparation PaperI.FollowLabel
open scoped Classical
namespace PaperII.YChart

variable {κ ρ : Type} {P δ τ β : ℝ} {T : Parameters 4} {r m a d v γ n : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

theorem chart_path (hres : Result T (jointAgenda 4) r m a d v γ τ β P δ F A)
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
    {J : CoefficientSpace 4} (hz : J ∈ chartPart A q ℓ g S sub j e .Ty) :
    ∃ (p : Gp) (σ : ℝ), PathInput ((2:ℝ)^e) (P^T.grid) (P^n) p σ J ∧
      σ*σ = 1 ∧ (∀ i, |p i| ≤ P^n) ∧ p 2 = 0 ∧ p 4 = 1 ∧
      1 ≤ P^n * |p 1| ∧ margin 4 (P^T.rank)/4 ≤ |p 1| ∧
      |p 0| ≤ margin 4 (P^T.rank)/2 ∧ |p 3| ≤ 2*(P^d)⁻¹ ∧ |p 5| ≤ 2*(P^d)⁻¹ := by
  obtain ⟨Y,⟨_,⟨_,z,hz,hx'⟩,⟨_,t,l⟩,⟨_,hx⟩,he⟩,rfl⟩ := hz
  have hm := ((A.unique _).mp (A.legal _ _ hx').1).unique (A.valid_mode t l _ hx) hx'
  subst t
  have h := assigned_path hres hP hnrm hcut hv z hz l (FollowLabel.diagonalState (ℓ (q j)) Y)
    (g j) hx e he hH hr hjet hn hU hbnd
  rw [representative_pullback] at h
  exact h

#print axioms chart_path

end PaperII.YChart
