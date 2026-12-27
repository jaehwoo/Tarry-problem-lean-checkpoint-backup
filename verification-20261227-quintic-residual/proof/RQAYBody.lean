import DMotion
import RQAYClock
import RQFBody

/-! I1596–1609. Right multiplication by the inverse frame changes
the first two body rates to α+τ′ and β−τδ. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (left_deriv)
namespace PaperII.RYChart

def shearFrame (τ : ℝ) : Gp := ![τ,0,0,0,0,0]
def move (x : Gp) (τ : ℝ) := originalUpperAffineComp x (shearFrame τ)
def based (x : ℝ → Gp) (τ : ℝ → ℝ) (t : ℝ) :=
  originalUpperRelativeFrame (move (x 0) (τ 0)) (move (x t) (τ t))

theorem change_bound {τ B : ℝ} (ht : |τ| ≤ B) : ‖shearFrame τ‖ ≤ B := by
  have hp := (abs_nonneg _).trans ht
  apply (pi_norm_le_iff_of_nonneg hp).mpr
  intro i
  fin_cases i <;> simp [shearFrame,Real.norm_eq_abs,ht,hp]

theorem move_eq (x : Gp) (τ : ℝ) :
    move x τ = ![x 0+τ,x 1,x 2,x 3,x 4,x 5] := by
  ext i
  fin_cases i <;> simp [move,shearFrame,originalUpperAffineComp]

theorem based_zero (x : ℝ → Gp) (τ : ℝ → ℝ) : based x τ 0 = 0 :=
  originalUpperRelativeFrame_self _

theorem recover (x : ℝ → Gp) (τ : ℝ → ℝ) (t : ℝ) :
    originalUpperAffineComp
      (originalUpperAffineComp (move (x 0) (τ 0)) (based x τ t))
      (shearFrame (-τ t)) = x t := by
  rw [based,relative_comp,move_eq]
  ext i
  fin_cases i <;> simp [shearFrame,originalUpperAffineComp]

theorem move_deriv {x : ℝ → Gp} {τ : ℝ → ℝ} {v : Gp} {dτ t : ℝ} {I : Set ℝ}
    (hx : HasDerivWithinAt x (originalUpperBodyVelocity (x t) v) I t)
    (ht : HasDerivWithinAt τ dτ I t) (hτ : v 2 = τ t * v 4) :
    HasDerivWithinAt (fun y => move (x y) (τ y))
      (originalUpperBodyVelocity (move (x t) (τ t))
        ![v 0+dτ,v 1-τ t*v 3,0,v 3,v 4,v 5]) I t := by
  have h := hasDerivWithinAt_pi.mp hx
  simp only [move_eq]
  apply hasDerivWithinAt_pi.mpr
  intro i
  fin_cases i
  · exact (h 0).add ht
  · change HasDerivWithinAt (fun s => x s 1)
      (v 1-τ t*v 3 + (x t 0+τ t)*v 3) I t
    rw [show v 1-τ t*v 3 + (x t 0+τ t)*v 3 = v 1 + x t 0 * v 3 by ring]
    exact h 1
  · change HasDerivWithinAt (fun s => x s 2)
      (0+(x t 0+τ t)*v 4+x t 1*v 5) I t
    rw [show 0+(x t 0+τ t)*v 4+x t 1*v 5 = v 2+x t 0*v 4+x t 1*v 5 by rw [hτ]; ring]
    exact h 2
  · exact h 3
  · exact h 4
  · exact h 5

theorem based_deriv {x : ℝ → Gp} {τ : ℝ → ℝ} {v : Gp} {dτ t : ℝ} {I : Set ℝ}
    (hx : HasDerivWithinAt x (originalUpperBodyVelocity (x t) v) I t)
    (ht : HasDerivWithinAt τ dτ I t) (hτ : v 2 = τ t * v 4) :
    HasDerivWithinAt (based x τ)
      (originalUpperBodyVelocity (based x τ t)
        ![v 0+dτ,v 1-τ t*v 3,0,v 3,v 4,v 5]) I t :=
  left_deriv (originalUpperAffineInv (move (x 0) (τ 0))) (move_deriv hx ht hτ)

#print axioms change_bound
#print axioms move_eq
#print axioms based_zero
#print axioms recover
#print axioms move_deriv
#print axioms based_deriv
end PaperII.RYChart
end

/-! I1596–1609. The primitive clock fixes the Ty body rate, including
when the ordinary e coordinate is nonlinear. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularArcExpressions
open PaperII.VChart (ScaledSlot)
open PaperII.RFChart (firstRate)
namespace PaperII.RYChart

variable {K M : ℝ} {b : Five 5} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {i : Fin (A.F j).C.count}
    {t : Fin ((A.T j i).n+1)} {x : Base 5} {z : Gp} {I : Set ℝ}
    {σ δ : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

theorem normal_clock (hb : b.1.index = 4) (s : ℝ)
    (hs : s ∈ Ioo ((A.T j i).left t x) ((A.T j i).right t x)) :
    slotRate A j i x s 4 = 1 := by
  obtain ⟨_,han,hvel⟩ := (A.F j).actual_germ i (A.T j i) t x s hs
  rw [bodyRate_eq _ _ _ _ han.differentiableAt.hasDerivAt] at hvel
  have hv : originalAffineBodyCoordinates (sheetPath A j i x s) (deriv (sheetPath A j i x) s)
      b.1.index = ((A.F j).arc i (A.T j i) t).v (x,s) := hvel
  rw [hb] at hv
  rw [slotRate,sheet_rate A j i t x s hs,hv,div_self (((A.F j).arc i (A.T j i) t).nz x s hs)]

def yRate (u du : Gp) : Gp := ![u 0+du 2,u 1-u 2*u 3,0,u 3,1,u 5]

def yPath (A : Sheet b K M q) (j : Fin 6) (i : Fin (A.F j).C.count) (x : Base 5)
    (f : ℝ → Gp) (ψ : ℝ → ℝ) (δ : ℝ) :=
  based (fun y => f (δ*y)) (fun y => slotRate A j i x (ψ (δ*y)) 2)

theorem scaled_body (h : ScaledSlot A j i t x z I σ δ f ψ) (hb : b.1.index = 4)
    (y : ℝ) (hy : y ∈ Icc 0 4) :
    let s := ψ (δ*y)
    let g := yPath A j i x f ψ δ
    HasDerivWithinAt g (originalUpperBodyVelocity (g y)
      ((σ*δ) • yRate (slotRate A j i x s) (firstRate A j i x s))) (Icc 0 4) y := by
  intro s g
  let u := slotRate A j i x s
  let du := firstRate A j i x s
  let v : Gp := fun l => σ*δ * u l
  have hu : u 4 = 1 := normal_clock hb _ (h.gap (h.member y hy))
  have hv (l : Fin 6) : v l = u l * v 4 := by simp only [v,hu,mul_one]; ring
  have hs (l : Fin 6) : HasDerivWithinAt (fun a => slotRate A j i x (ψ (δ*a)) l)
      (σ*δ*du l) (Icc 0 4) y := h.observed_step y hy (.inl l) 0
  have hx : HasDerivWithinAt (fun a => f (δ*a)) (originalUpperBodyVelocity (f (δ*y)) v)
      (Icc 0 4) y := h.body y hy
  have hd := based_deriv hx (hs 2) (hv 2)
  have he : ![v 0+σ*δ*du 2,v 1-u 2*v 3,0,v 3,v 4,v 5] =
      (σ*δ) • yRate u du := by
    ext l
    fin_cases l <;> simp [v,hu,yRate] <;> ring
  change HasDerivWithinAt g (originalUpperBodyVelocity (g y) ((σ*δ) • yRate u du)) (Icc 0 4) y
  rw [← he]
  exact hd

#print axioms normal_clock
#print axioms scaled_body
end PaperII.RYChart
end
