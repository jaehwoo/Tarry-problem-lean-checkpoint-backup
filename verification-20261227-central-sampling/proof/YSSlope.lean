import YSField
import YSRoster
/-! The numerator loses all dependence on τ and τ′. This equality
must precede the relative comparison, including when it vanishes. -/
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

def numerator (u v : Gp) : ℝ :=
  v 3*u 1-u 3*v 1-u 3*u 3*u 0

def betaPrime (u v : Gp) : ℝ :=
  v 1 - (v 2*u 3+u 2*v 3)

def slope (u v : Gp) : ℝ :=
  (v 3 * yRate u v 1 - u 3 * betaPrime u v)/(yRate u v 1)^2

theorem quotient_identity (u v : Gp) (hb : yRate u v 1 ≠ 0) :
    (slope u v - (u 3/yRate u v 1)^2 * yRate u v 0) / yRate u v 1 =
      numerator u v/(yRate u v 1)^3 := by
  have he : v 3 * yRate u v 1 - u 3 * betaPrime u v - u 3^2*yRate u v 0 =
      numerator u v := by
    simp [yRate,numerator,betaPrime]
    ring
  unfold slope
  rw [← he]
  field_simp
  ring_nf
  simp

theorem slope_deriv (S : ScaledSlot A j h t x z I σ δ f ψ)
    (y : ℝ) (hy : y ∈ Icc 0 4)
    (hb : gaugeRate A j h x (ψ (δ*y)) 1 ≠ 0) :
    let u := slotRate A j h x (ψ (δ*y))
    let v := firstRate A j h x (ψ (δ*y))
    let w := fun a => gaugeRate A j h x (ψ (δ*a))
    HasDerivWithinAt (fun a => w a 3 / w a 1) (σ*δ*slope u v) (Icc 0 4) y := by
  intro u v w
  have hs (i : Fin 6) :
      HasDerivWithinAt (fun a => slotRate A j h x (ψ (δ*a)) i)
        (σ*δ*v i) (Icc (0:ℝ) 4) y := S.observed_step y hy (.inl i) 0
  have hd : HasDerivWithinAt (fun a => w a 1) (σ*δ*betaPrime u v) (Icc 0 4) y := by
    convert (hs 1).sub ((hs 2).mul (hs 3)) using 1
    unfold betaPrime u
    ring
  have he : HasDerivWithinAt (fun a => w a 3) (σ*δ*v 3) (Icc 0 4) y := hs 3
  convert he.div hd hb using 1
  change _ = (σ*δ*v 3*yRate u v 1-u 3*(σ*δ*betaPrime u v))/(yRate u v 1)^2
  unfold slope
  ring

theorem y_system (S : ScaledSlot A j h t x z I σ δ f ψ) (hb : b.1.index = 4) :
    let w := fun a => gaugeRate A j h x (ψ (δ*a))
    let g := yPath A j h x f ψ δ
    System g (fun a => σ*δ*w a 0) (fun a => σ*δ*w a 1)
      (fun a => σ*δ*w a 3) (fun a => σ*δ*w a 5) (σ*δ) := by
  intro w g a ha
  have he : ![σ*δ*w a 0,σ*δ*w a 1,0,σ*δ*w a 3,σ*δ,σ*δ*w a 5] = (σ*δ) • w a := by
    ext i
    fin_cases i <;> simp [w,gaugeRate,yRate]
  rw [he]
  exact scaled_body S hb a ha

#print axioms quotient_identity
#print axioms slope_deriv
#print axioms y_system
end PaperII.YChart.Swap

