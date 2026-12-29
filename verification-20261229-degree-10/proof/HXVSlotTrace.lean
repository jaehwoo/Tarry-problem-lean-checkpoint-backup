import CurveSlot

/-! Degree10 regular d-chart. A signed half-slot and its original sheet data. -/
noncomputable section
open Set PaperI PaperI.GlobalChart PaperI.OriginalNets PaperI.RegularSectionDifferential
open PaperI.ShellAssembly PaperI.OriginalPiecePacking PaperI.RegularJointAssembly

namespace PaperII.XVChart

structure DTrace (K H : ℝ) (J : CoefficientSpace 10) (σ : ℝ) (f : ℝ → Gp) : Prop where
  sign : σ*σ = 1
  initial : ‖f 0‖ ≤ 1/2
  level : ∀ t ∈ Icc 0 (H/2), f t 3 = σ*t
  fixed : ∀ α, |J α| ≤ 2*K
  window : ∀ t ∈ Icc 0 (H/2), ∀ α, |originalUpperCoefficientPullback J (f t) α| ≤ 2*K

/-- Records the common correction, owner, prepared gap and ordinary parameter
for all points of the trace. -/
def OnSlot {r B : ℕ} {K M U : ℝ} {b : Five 10}
    (F : Family b K M r B U) (l : F.Labels) (x : Base 10) (z : Gp)
    (e m : ℕ) (σ : ℝ) (f : ℝ → Gp) : Prop :=
  let i := l.1
  let j := l.2.1.1
  let h := l.2.1.2.1
  let I := Icc 0 (((2:ℝ)^e)/2)
  ∃ t d n u p w, ∃ (ψ : ℝ → ℝ), l.2.1.2.2 = .inr (t,d) ∧ l.2.2 = some (n,some e) ∧
    Sum.elim x (originalUpperAffineComp z u) ∈ (F.A i).owner l.2 ∧
    GlobalChart.Sampled F i x z j h t e m u p w ∧ u 3 = 0 ∧ f 0 = u ∧
    ψ 0 = originalUpperAffineComp z u j ∧ (StrictMonoOn ψ I ∨ StrictAntiOn ψ I) ∧
    ∀ y ∈ I, ψ y ∈ Icc (min p w) (max p w) ∧
      f y = originalUpperRelativeFrame z (path ((F.A i).F j) h x (ψ y)) ∧ f y 3 = σ*y

theorem DTrace.u_level {K H σ : ℝ} {J : CoefficientSpace 10} {f : ℝ → Gp}
    (h : DTrace K H J σ f) (hH : 0 ≤ H) : f 0 3 = 0 := by
  simpa only [mul_zero] using h.level 0 ⟨le_rfl,by positivity⟩

#print axioms DTrace.u_level
end PaperII.XVChart
