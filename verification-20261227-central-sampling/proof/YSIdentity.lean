import YSTimeGrid
import YFullMap

/-! II1039. Match the complete physical row computation, including both
off-triangular entries, with the affine changes used on coefficients. -/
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

open PaperII.AChart

theorem linear_identity (r₀ r : ℝ) (g : Gp) :
    physicalLinear (full r₀ r g) = fullLinear r₀ r g := by
  funext i k
  fin_cases i <;> fin_cases k <;>
    simp [physicalLinear,basisRow,fullLinear,full,image] <;> ring_nf
  simp

theorem shift_identity (r₀ r : ℝ) (g : Gp) :
    physicalShift (full r₀ r g) = fullShift r₀ g := by
  funext i
  fin_cases i <;> simp [physicalShift,basisRow,fullShift,full,image]
  ring

theorem samples_identity (m : Model) (T : ℕ → ℝ) :
    let F := fun s => gaugeRate A j h x (ψ (δ*s))
    let r := fun s => F s 3/F s 1
    let g := yPath A j h x f ψ δ
    let G := swPath A j h x f ψ δ
    linearSamples m G T = (fun i => fullLinear (r 0) (r (T i.val)) (g (T i.val))) ∧
      shiftSamples m G T = (fun i => fullShift (r 0) (g (T i.val))) := by
  intro F r g G
  exact ⟨funext (fun i => linear_identity (r 0) (r (T i.val)) (g (T i.val))),
    funext (fun i => shift_identity (r 0) (r (T i.val)) (g (T i.val)))⟩

#print axioms linear_identity
#print axioms shift_identity
#print axioms samples_identity
end PaperII.YChart.Swap

