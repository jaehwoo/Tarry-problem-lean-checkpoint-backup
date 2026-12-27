import YBGrid

/-! The relative and absolute choices of origin lead to distinct grids.
Here we keep the original relative b level of I1631 exactly. -/

noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel signed_rate_bound)
open PaperII.AChart (Model)
open PaperII.AChart.Triangular
namespace PaperII.YChart.Swap

variable {K M D L R U V W s σ ε δ : ℝ} {r N m e : ℕ} {b : Five 4}
    {C : Five 4 → ℝ} {F : Family b K M r N D} {l : F.Labels}
    {x : Base 4} {z : Gp} {f : ℝ → Gp} {ψ : ℝ → ℝ} {J : CoefficientSpace 4}

theorem OnJetSlot.relative_b_levels (hs : OnJetSlot F l x z e m σ f ψ) (hb : b.1.index = 4)
    (hr : 1 ≤ r) (hs₀ : 0 < s) (h4 : s*4 ≤ ((2:ℝ)^e)/2)
    (hw : σ*s ≠ 0) (hε : 0 < ε) (h1 : ε ≤ 1)
    (hδ : 0 ≤ δ) (he : δ ≤ ε/2^24) (hsmall : 8*|σ*s| *D^2 ≤ δ*(2:ℝ)^e) :
    let G := F.A l.1
    let j := l.2.1.1
    let i := l.2.1.2.1
    let p := gaugeRate G j i x (ψ 0)
    let A := slotRate G j i x (ψ 0) 2
    let B := p 1+A*p 3
    B ≠ 0 → |A*p 3| ≤ |B|/2 → |σ*s| * |p 0| * |p 3| ≤ ε/2^24 * |B| →
      ∃ T : ℕ → ℝ, TimeGrid ε T ∧ ∀ k : ℕ, k ≤ 3 →
        originalUpperRelativeFrame (f 0) (f (s*T k)) 1 = σ*s*B*k := by
  intro G j i p A B hn ha hshort
  obtain ⟨t,_,u,v,w,_,_,hj,_,_,hv⟩ := hs.velocity hs₀ h4
  let X := fun y => f (s*y)
  let τ := fun y => slotRate G j i x (ψ (s*y)) 2
  let g := yPath G j i x f ψ s
  let a := fun y => gaugeRate G j i x (ψ (s*y))
  have hg : Flow g (fun y => centralRate (σ*s) (a y 0) (a y 1) (a y 3) (a y 5)) :=
    ⟨based_zero X τ,y_system hv hb⟩
  obtain ⟨T,hT,hb'⟩ := choose_b_times hw hε h1 hδ he hg
    (hj.toY.freeze hv hr hsmall) hn ha hshort
  refine ⟨T,hT,?_⟩
  intro k hk
  rw [← hb' k hk]
  have H := original_eq (z:=X 0) (τ₀:=τ 0) rfl (recover X τ (T k)).symm
  have h' : originalUpperRelativeFrame (X 0) (X (T k)) 1 =
      based X τ (T k) 1 + τ 0 * based X τ (T k) 3 := by rw [H];rfl
  simpa only [X,τ,mul_zero] using h'

#print axioms OnJetSlot.relative_b_levels
end PaperII.YChart.Swap
