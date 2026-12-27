import DMotion

/-! I1563–1569. The signed f clock has velocity s. At unit speed the
coefficients of C and D are β+αη+τ' and δ+η'. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (left_deriv)
namespace PaperII.FChart

def shearFrame (τ η : ℝ) : Gp := ![0,τ,0,η,0,0]

def move (x : Gp) (τ η : ℝ) := originalUpperAffineComp x (shearFrame τ η)

def based (x : ℝ → Gp) (τ η : ℝ → ℝ) (t : ℝ) :=
  originalUpperRelativeFrame (move (x 0) (τ 0) (η 0)) (move (x t) (τ t) (η t))

theorem change_bound {τ η B : ℝ} (ht : |τ| ≤ B) (he : |η| ≤ B) :
    ‖shearFrame τ η‖ ≤ B := by
  have hp := (abs_nonneg _).trans ht
  apply (pi_norm_le_iff_of_nonneg hp).mpr
  intro i
  fin_cases i <;> simp [shearFrame,Real.norm_eq_abs,ht,he,hp]

theorem move_eq (x : Gp) (τ η : ℝ) :
    move x τ η = ![x 0, x 1+τ+x 0*η, x 2, x 3+η, x 4, x 5] := by
  ext i
  fin_cases i <;> simp [move,shearFrame,originalUpperAffineComp]

theorem based_zero (x : ℝ → Gp) (τ η : ℝ → ℝ) : based x τ η 0 = 0 :=
  originalUpperRelativeFrame_self _

theorem recover (x : ℝ → Gp) (τ η : ℝ → ℝ) (t : ℝ) :
    originalUpperAffineComp
      (originalUpperAffineComp (move (x 0) (τ 0) (η 0)) (based x τ η t))
      (shearFrame (-τ t) (-η t)) = x t := by
  rw [based,relative_comp,move_eq]
  ext i
  fin_cases i <;> simp [shearFrame,originalUpperAffineComp]; ring

theorem level_eq (x : ℝ → Gp) (τ η : ℝ → ℝ) (t : ℝ) :
    based x τ η t 5 = x t 5 - x 0 5 := by
  have h := congrFun (recover x τ η t) 5
  change x 0 5 + 0 + based x τ η t 5 + 0 = x t 5 at h
  linarith only [h]

theorem move_deriv {x : ℝ → Gp} {τ η : ℝ → ℝ} {v : Gp} {dτ dη t : ℝ} {I : Set ℝ}
    (hx : HasDerivWithinAt x (originalUpperBodyVelocity (x t) v) I t)
    (ht : HasDerivWithinAt τ dτ I t) (he : HasDerivWithinAt η dη I t)
    (hτ : v 2 = τ t * v 5) (hη : v 4 = η t * v 5) :
    HasDerivWithinAt (fun y => move (x y) (τ y) (η y))
      (originalUpperBodyVelocity (move (x t) (τ t) (η t))
        ![v 0,v 1 + v 0*η t + dτ,0,v 3 + dη,0,v 5]) I t := by
  have h := hasDerivWithinAt_pi.mp hx
  simp only [move_eq]
  apply hasDerivWithinAt_pi.mpr
  intro i
  fin_cases i
  · exact h 0
  · change HasDerivWithinAt (fun s => x s 1 + τ s + x s 0 * η s)
      (v 1 + v 0*η t + dτ + x t 0 * (v 3+dη)) I t
    convert ((h 1).add ht).add ((h 0).mul he) using 1
    change _ = v 1 + x t 0 * v 3 + dτ + (v 0 * η t + x t 0 * dη)
    ring
  · change HasDerivWithinAt (fun s => x s 2)
      (0 + x t 0*0 + (x t 1 + τ t + x t 0*η t)*v 5) I t
    convert h 2 using 1
    change _ = v 2 + x t 0 * v 4 + x t 1 * v 5
    rw [hτ,hη]
    ring
  · exact (h 3).add he
  · change HasDerivWithinAt (fun s => x s 4) (0 + (x t 3 + η t)*v 5) I t
    convert h 4 using 1
    change _ = v 4 + x t 3 * v 5
    rw [hη]
    ring
  · exact h 5

theorem based_deriv {x : ℝ → Gp} {τ η : ℝ → ℝ} {v : Gp} {dτ dη t : ℝ} {I : Set ℝ}
    (hx : HasDerivWithinAt x (originalUpperBodyVelocity (x t) v) I t)
    (ht : HasDerivWithinAt τ dτ I t) (he : HasDerivWithinAt η dη I t)
    (hτ : v 2 = τ t * v 5) (hη : v 4 = η t * v 5) :
    HasDerivWithinAt (based x τ η)
      (originalUpperBodyVelocity (based x τ η t)
        ![v 0,v 1 + v 0*η t + dτ,0,v 3 + dη,0,v 5]) I t :=
  left_deriv (originalUpperAffineInv (move (x 0) (τ 0) (η 0))) (move_deriv hx ht he hτ hη)

#print axioms change_bound
#print axioms move_eq
#print axioms based_zero
#print axioms recover
#print axioms level_eq
#print axioms move_deriv
#print axioms based_deriv
end PaperII.FChart
