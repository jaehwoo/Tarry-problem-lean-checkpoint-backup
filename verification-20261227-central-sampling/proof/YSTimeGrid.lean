import YSChosen
import YTimeWindow

/-! II1037. Evaluate the normalized physical block and shift on the
same original-b time grid, without assuming exact arithmetic times. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel rel_of_jet Span ScaledSlot)
open PaperII.FChart (firstRate)
namespace PaperII.YChart.Swap
variable {r e : ℕ} {K M U : ℝ} {b : Five 4} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 4} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

open PaperI.SamplingScaling PaperII.AChart

theorem kind_of_branch {B u a θ : ℝ} (ha : Branch B u a θ) :
    ∃ m : Model, Kind m a := by
  rcases ha with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact ⟨.Cd,.inr ⟨rfl,rfl⟩⟩
  · exact ⟨.Md,.inl ⟨rfl,rfl⟩⟩

def linearSamples (m : Model) (g : Row → ℝ → Row) (T : ℕ → ℝ) (i : Fin m.m) :=
  physicalLinear (fun p => g p (T i.val))

def shiftSamples (m : Model) (g : Row → ℝ → Row) (T : ℕ → ℝ) (i : Fin m.m) :=
  physicalShift (fun p => g p (T i.val))

theorem grid_close {a X Y Z B : ℝ} {m : Model} {T : ℕ → ℝ} (hm : Kind m a)
    (hv : ∀ (p : Row) (s : ℝ), s ∈ Icc 0 4 →
      ‖normalized A j h x f ψ δ X Y Z p s-model a s p‖ ≤ 4194304*(1/B^4)*‖p‖)
    (hT : TimeGrid ε T) (hsmall : 8388608*(1/B^4) ≤ ε) :
    let g := swPath A j h x f ψ δ
    FullClose m ε
      (fun i => conjugateLinear (invScale X Y Z) (linearSamples m g T i))
      (fun i => conjugateShift (invScale X Y Z) (shiftSamples m g T i)) := by
  intro g
  have h4 : m.m ≤ 4 := by cases m <;> decide
  have hw (i : Fin m.m) := hT.2 i.val (by omega)
  have he := physical_close hm hv (fun i => T i.val) (fun i => (hw i).1) (fun i => (hw i).2)
  have hl : 4194304*(1/B^4)+8*(ε/4096) ≤ ε := by
    linarith only [hsmall,show 0 ≤ 1/B^4 by positivity]
  exact ⟨fun i l k => (he.1 i l k).trans hl,fun i l => (he.2 i l).trans hl⟩

#print axioms kind_of_branch
#print axioms grid_close
end PaperII.YChart.Swap

