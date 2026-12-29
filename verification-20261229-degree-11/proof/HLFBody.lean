import FGauge
import HLFSlot

/-! Exact stopped body equations in the time parameter y on [0,4].
The common signed speed is σδ, with δ the spacing in this module. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularArcExpressions
open PaperII.LVChart (ScaledSlot)
namespace PaperII.LFChart
open PaperII.FChart

variable {K M : ℝ} {b : Five 11} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {i : Fin (A.F j).C.count}
    {t : Fin ((A.T j i).n+1)} {x : Base 11} {z : Gp} {I : Set ℝ}
    {σ δ : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

theorem normal_clock (hb : b.1.index = 5) (s : ℝ)
    (hs : s ∈ Ioo ((A.T j i).left t x) ((A.T j i).right t x)) :
    slotRate A j i x s 5 = 1 := by
  obtain ⟨_,han,hvel⟩ := (A.F j).actual_germ i (A.T j i) t x s hs
  rw [bodyRate_eq _ _ _ _ han.differentiableAt.hasDerivAt] at hvel
  have hv : originalAffineBodyCoordinates (sheetPath A j i x s) (deriv (sheetPath A j i x) s)
      b.1.index = ((A.F j).arc i (A.T j i) t).v (x,s) := hvel
  rw [hb] at hv
  rw [slotRate,sheet_rate A j i t x s hs,hv,div_self (((A.F j).arc i (A.T j i) t).nz x s hs)]

def firstRate (A : Sheet b K M q) (j : Fin 6) (i : Fin (A.F j).C.count) (x : Base 11)
    (s : ℝ) (v : Fin 6) := (A.F j).val i x (jet (observed (.inl v)) 1) s

def fRate (u du : Gp) : Gp := ![u 0,u 1 + u 0*u 4 + du 2,0,u 3 + du 4,0,1]

def fPath (A : Sheet b K M q) (j : Fin 6) (i : Fin (A.F j).C.count) (x : Base 11)
    (f : ℝ → Gp) (ψ : ℝ → ℝ) (δ : ℝ) :=
  based (fun y => f (δ*y)) (fun y => slotRate A j i x (ψ (δ*y)) 2)
    (fun y => slotRate A j i x (ψ (δ*y)) 4)

theorem scaled_body (h : ScaledSlot A j i t x z I σ δ f ψ) (hb : b.1.index = 5)
    (y : ℝ) (hy : y ∈ Icc 0 4) :
    let s := ψ (δ*y)
    let g := fPath A j i x f ψ δ
    HasDerivWithinAt g (originalUpperBodyVelocity (g y)
      ((σ*δ) • fRate (slotRate A j i x s) (firstRate A j i x s))) (Icc 0 4) y := by
  intro s g
  let u := slotRate A j i x s
  let du := firstRate A j i x s
  let v : Gp := fun l => σ*δ * u l
  have hu : u 5 = 1 := normal_clock hb _ (h.gap (h.member y hy))
  have hv (l : Fin 6) : v l = u l * v 5 := by simp only [v,hu,mul_one]; ring
  have hs (l : Fin 6) : HasDerivWithinAt (fun a => slotRate A j i x (ψ (δ*a)) l)
      (σ*δ*du l) (Icc 0 4) y := h.observed_step y hy (.inl l) 0
  have hx : HasDerivWithinAt (fun a => f (δ*a)) (originalUpperBodyVelocity (f (δ*y)) v)
      (Icc 0 4) y := h.body y hy
  have hd := based_deriv hx (hs 2) (hs 4) (hv 2) (hv 4)
  have he : ![v 0,v 1 + v 0 * u 4 + σ*δ*du 2,0,v 3+σ*δ*du 4,0,v 5] =
      (σ*δ) • fRate u du := by
    ext l
    fin_cases l <;> simp [v,hu,fRate] <;> ring
  change HasDerivWithinAt g (originalUpperBodyVelocity (g y) ((σ*δ) • fRate u du)) (Icc 0 4) y
  rw [← he]
  exact hd

theorem fPath_level {J : CoefficientSpace 11} {H : ℝ}
    (A : Sheet b K M q) (j : Fin 6) (i : Fin (A.F j).C.count) (x : Base 11)
    (h : FTrace K H J σ f) (hδ : 0 < δ) (hl : δ*4 ≤ H/2)
    (ψ : ℝ → ℝ) (y : ℝ) (hy : y ∈ Icc 0 4) :
    fPath A j i x f ψ δ y 5 = σ*δ*y := by
  have hH : 0 ≤ H := by linarith
  have hm : δ*y ∈ Icc 0 (H/2) :=
    ⟨mul_nonneg hδ.le hy.1,(mul_le_mul_of_nonneg_left hy.2 hδ.le).trans hl⟩
  rw [fPath,level_eq,h.level _ hm,mul_zero,h.u_level hH,sub_zero,mul_assoc]

#print axioms normal_clock
#print axioms scaled_body
#print axioms fPath_level
end PaperII.LFChart
