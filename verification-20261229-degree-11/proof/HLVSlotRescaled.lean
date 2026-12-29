import HLVSlotArc
import DSlotInverse

/-! The ordinary parameter, relative frame, and signed derivative on the
closed rescaled interval. The same inverse clock acts on every legal jet. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularArcExpressions
open PaperI.RegularJointOrbit

namespace PaperII.LVChart

variable {K M : ℝ} {b : Five 11} {q : Fin 5 → ℝ}

structure ScaledSlot (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count)
    (t : Fin ((A.T j h).n+1)) (x : Base 11) (z : Gp) (I : Set ℝ)
    (σ δ : ℝ) (f : ℝ → Gp) (ψ : ℝ → ℝ) : Prop where
  gap : I ⊆ Ioo ((A.T j h).left t x) ((A.T j h).right t x)
  member : ∀ y ∈ Icc 0 4, ψ (δ*y) ∈ I
  relative : ∀ y ∈ Icc 0 4, f (δ*y) = originalUpperRelativeFrame z (sheetPath A j h x (ψ (δ*y)))
  inverse : ∀ y ∈ Icc 0 4, HasDerivWithinAt (fun s => ψ (δ*s))
    (σ*δ / ((A.F j).arc h (A.T j h) t).v (x,ψ (δ*y))) (Icc 0 4) y

namespace ScaledSlot
variable {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count} {t : Fin ((A.T j h).n+1)}
    {x : Base 11} {z : Gp} {I : Set ℝ} {σ δ : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}
    (H : ScaledSlot A j h t x z I σ δ f ψ)
include H

theorem step (y : ℝ) (hy : y ∈ Icc 0 4) (w : RosterExpr 11)
    (hw : w.legal ((A.F j).C.sectionMap h) b.1.index (RegularArcExpressions.pack x (ψ (δ*y))))
    (a : ℕ) :
    HasDerivWithinAt (fun s => (A.F j).val h x (jet w a) (ψ (δ*s)))
      (σ*δ * (A.F j).val h x (jet w (a+1)) (ψ (δ*y))) (Icc 0 4) y := by
  have hm := H.gap (H.member y hy)
  have hd := (A.F j).jet_step h (A.T j h) t x _ hm w hw a
  have hn := ((A.F j).arc h (A.T j h) t).nz x (ψ (δ*y)) hm
  have hi := hd.comp_hasDerivWithinAt y (H.inverse y hy)
  rw [mul_assoc,mul_div_cancel₀ _ hn,mul_comm _ (σ*δ)] at hi
  exact hi

theorem observed_step (y : ℝ) (hy : y ∈ Icc 0 4) (v : Observations 11) (a : ℕ) :
    HasDerivWithinAt (fun s => (A.F j).val h x (jet (observed v) a) (ψ (δ*s)))
      (σ*δ * (A.F j).val h x (jet (observed v) (a+1)) (ψ (δ*y))) (Icc 0 4) y := by
  apply H.step y hy (observed v) _ a
  have hr := (A.F j).basic_legal h (A.T j h) t x _ (H.gap (H.member y hy))
  cases v with
  | inl v => exact hr.1 v
  | inr v => exact hr.2 (jointOutputPoly v)

end ScaledSlot
#print axioms ScaledSlot.step
#print axioms ScaledSlot.observed_step
end PaperII.LVChart
