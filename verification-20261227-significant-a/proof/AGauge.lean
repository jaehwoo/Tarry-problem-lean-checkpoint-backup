import DMotion

/-! I1585–1588. Move by the inverse frame and base at the correction. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (left_deriv)
namespace PaperII.AChart

def shearFrame (β τ : ℝ) : Gp := ![0,0,0,-β,-τ,0]

def move (x : Gp) (β τ : ℝ) := originalUpperAffineComp x (shearFrame β τ)

def based (x : ℝ → Gp) (β τ : ℝ → ℝ) (t : ℝ) :=
  originalUpperRelativeFrame (move (x 0) (β 0) (τ 0)) (move (x t) (β t) (τ t))

theorem change_bound {β τ B : ℝ} (ht : |β| ≤ B) (he : |τ| ≤ B) :
    ‖shearFrame β τ‖ ≤ B := by
  have hp := (abs_nonneg _).trans ht
  apply (pi_norm_le_iff_of_nonneg hp).mpr
  intro i
  fin_cases i <;> simp [shearFrame,Real.norm_eq_abs,ht,he,hp]

theorem move_eq (x : Gp) (β τ : ℝ) :
    move x β τ = ![x 0, x 1-x 0*β, x 2-x 0*τ, x 3-β, x 4-τ, x 5] := by
  ext i
  fin_cases i <;> simp [move,shearFrame,originalUpperAffineComp,sub_eq_add_neg]

theorem based_zero (x : ℝ → Gp) (β τ : ℝ → ℝ) : based x β τ 0 = 0 :=
  originalUpperRelativeFrame_self _

theorem recover (x : ℝ → Gp) (β τ : ℝ → ℝ) (t : ℝ) :
    originalUpperAffineComp
      (originalUpperAffineComp (move (x 0) (β 0) (τ 0)) (based x β τ t))
      (shearFrame (-β t) (-τ t)) = x t := by
  rw [based,relative_comp,move_eq]
  ext i
  fin_cases i <;> simp [shearFrame,originalUpperAffineComp]

theorem level_eq (x : ℝ → Gp) (β τ : ℝ → ℝ) (t : ℝ) :
    based x β τ t 0 = x t 0 - x 0 0 := by
  have h := congrFun (recover x β τ t) 0
  change x 0 0 + 0 + based x β τ t 0 + 0 = x t 0 at h
  linarith only [h]

theorem move_deriv {x : ℝ → Gp} {β τ : ℝ → ℝ} {v : Gp} {dβ dτ t : ℝ} {I : Set ℝ}
    (hx : HasDerivWithinAt x (originalUpperBodyVelocity (x t) v) I t)
    (ht : HasDerivWithinAt β dβ I t) (he : HasDerivWithinAt τ dτ I t)
    (hβ : v 1 = β t * v 0) (hτ : v 2 = τ t * v 0) :
    HasDerivWithinAt (fun y => move (x y) (β y) (τ y))
      (originalUpperBodyVelocity (move (x t) (β t) (τ t))
        ![v 0,0,0,v 3 - dβ,v 4 + β t*v 5 - dτ,v 5]) I t := by
  have h := hasDerivWithinAt_pi.mp hx
  simp only [move_eq]
  apply hasDerivWithinAt_pi.mpr
  intro i
  fin_cases i
  · exact h 0
  · change HasDerivWithinAt (fun s => x s 1 - x s 0 * β s)
      (0 + x t 0 * (v 3-dβ)) I t
    convert (h 1).sub ((h 0).mul ht) using 1
    change _ = v 1 + x t 0 * v 3 - (v 0 * β t + x t 0 * dβ)
    rw [hβ]; ring
  · change HasDerivWithinAt (fun s => x s 2 - x s 0 * τ s)
      (0 + x t 0*(v 4 + β t*v 5 - dτ) + (x t 1 - x t 0*β t)*v 5) I t
    convert (h 2).sub ((h 0).mul he) using 1
    change _ = v 2 + x t 0 * v 4 + x t 1 * v 5 - (v 0 * τ t + x t 0 * dτ)
    rw [hτ]; ring
  · exact (h 3).sub ht
  · change HasDerivWithinAt (fun s => x s 4 - τ s)
      (v 4 + β t*v 5 - dτ + (x t 3 - β t)*v 5) I t
    convert (h 4).sub he using 1
    change _ = v 4 + x t 3 * v 5 - dτ
    ring
  · exact h 5

theorem based_deriv {x : ℝ → Gp} {β τ : ℝ → ℝ} {v : Gp} {dβ dτ t : ℝ} {I : Set ℝ}
    (hx : HasDerivWithinAt x (originalUpperBodyVelocity (x t) v) I t)
    (ht : HasDerivWithinAt β dβ I t) (he : HasDerivWithinAt τ dτ I t)
    (hβ : v 1 = β t * v 0) (hτ : v 2 = τ t * v 0) :
    HasDerivWithinAt (based x β τ)
      (originalUpperBodyVelocity (based x β τ t)
        ![v 0,0,0,v 3 - dβ,v 4 + β t*v 5 - dτ,v 5]) I t :=
  left_deriv (originalUpperAffineInv (move (x 0) (β 0) (τ 0))) (move_deriv hx ht he hβ hτ)

#print axioms change_bound
#print axioms move_eq
#print axioms based_zero
#print axioms recover
#print axioms level_eq
#print axioms move_deriv
#print axioms based_deriv
end PaperII.AChart

