import DMotion

/-! I1596–1609. Right multiplication by the inverse frame changes
the first two body rates to α+τ′ and β−τδ. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (left_deriv)
namespace PaperII.YChart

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
end PaperII.YChart
