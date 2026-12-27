import SXVChartCondition
import PaperILean.OriginalUpperBodyFlow

/-! I1535–1548 and II1339–1360. Right multiplication by the inverse moving
gauge, followed by the fixed change of initial frame, on an arbitrary
parameter domain. The derivative uses the original body velocity. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.SVChart

def moving (x : Gp) (b e : ℝ) : Gp := originalUpperAffineComp x (gauge (-b) (-e))

def moved (x : ℝ → Gp) (b e : ℝ → ℝ) (t : ℝ) : Gp :=
  originalUpperRelativeFrame (moving (x 0) (b 0) (e 0)) (moving (x t) (b t) (e t))

def movedRate (v : Gp) (b e db de : ℝ) : Gp :=
  ![v 0 + db,v 1 - b*v 3,v 2 - b*v 4 - e*(v 1 - b*v 3),v 3,v 4 - e*v 3,v 5 - de]

theorem moving_eq (x : Gp) (b e : ℝ) :
    moving x b e = ![x 0+b,x 1,x 2-x 1*e,x 3,x 4-x 3*e,x 5-e] := by
  ext i
  fin_cases i <;> simp [moving,gauge,originalUpperAffineComp] <;> ring

theorem moved_zero (x : ℝ → Gp) (b e : ℝ → ℝ) : moved x b e 0 = 0 :=
  originalUpperRelativeFrame_self _

theorem moved_comp (x : ℝ → Gp) (b e : ℝ → ℝ) (t : ℝ) :
    originalUpperAffineComp
      (originalUpperAffineComp (moving (x 0) (b 0) (e 0)) (moved x b e t))
      (gauge (b t) (e t)) = x t := by
  rw [moved,relative_comp,moving_eq]
  ext i
  fin_cases i <;> simp [gauge,originalUpperAffineComp]

theorem moved_d (x : ℝ → Gp) (b e : ℝ → ℝ) (t : ℝ) :
    moved x b e t 3 = x t 3 - x 0 3 := by
  have h := congrFun (moved_comp x b e t) 3
  rw [moving_eq] at h
  change x 0 3 + moved x b e t 3 + 0 = x t 3 at h
  linarith only [h]

theorem left_deriv (l : Gp) {x : ℝ → Gp} {v : Gp} {t : ℝ} {I : Set ℝ}
    (hx : HasDerivWithinAt x (originalUpperBodyVelocity (x t) v) I t) :
    HasDerivWithinAt (fun s => originalUpperAffineComp l (x s))
      (originalUpperBodyVelocity (originalUpperAffineComp l (x t)) v) I t := by
  have h := hasDerivWithinAt_pi.mp hx
  apply hasDerivWithinAt_pi.mpr
  intro i
  fin_cases i
  · exact (h 0).const_add (l 0)
  · change HasDerivWithinAt (fun s => l 1 + x s 1 + l 0 * x s 3)
      (v 1 + (l 0 + x t 0) * v 3) I t
    convert ((h 1).const_add (l 1)).add ((h 3).const_mul (l 0)) using 1
    change v 1 + (l 0 + x t 0) * v 3 = v 1 + x t 0 * v 3 + l 0 * v 3
    ring
  · change HasDerivWithinAt (fun s => l 2 + x s 2 + l 0 * x s 4 + l 1 * x s 5)
      (v 2 + (l 0 + x t 0) * v 4 + (l 1 + x t 1 + l 0 * x t 3) * v 5) I t
    convert (((h 2).const_add (l 2)).add ((h 4).const_mul (l 0))).add
      ((h 5).const_mul (l 1)) using 1
    change v 2 + (l 0 + x t 0) * v 4 + (l 1 + x t 1 + l 0 * x t 3) * v 5 =
      v 2 + x t 0 * v 4 + x t 1 * v 5 + l 0 * (v 4 + x t 3 * v 5) + l 1 * v 5
    ring
  · exact (h 3).const_add (l 3)
  · change HasDerivWithinAt (fun s => l 4 + x s 4 + l 3 * x s 5)
      (v 4 + (l 3 + x t 3) * v 5) I t
    convert ((h 4).const_add (l 4)).add ((h 5).const_mul (l 3)) using 1
    change v 4 + (l 3 + x t 3) * v 5 = v 4 + x t 3 * v 5 + l 3 * v 5
    ring
  · exact (h 5).const_add (l 5)

theorem moving_deriv {x : ℝ → Gp} {b e : ℝ → ℝ} {v : Gp} {db de t : ℝ} {I : Set ℝ}
    (hx : HasDerivWithinAt x (originalUpperBodyVelocity (x t) v) I t)
    (hb : HasDerivWithinAt b db I t) (he : HasDerivWithinAt e de I t) :
    HasDerivWithinAt (fun s => moving (x s) (b s) (e s))
      (originalUpperBodyVelocity (moving (x t) (b t) (e t))
        (movedRate v (b t) (e t) db de)) I t := by
  have h := hasDerivWithinAt_pi.mp hx
  simp only [moving_eq]
  apply hasDerivWithinAt_pi.mpr
  intro i
  fin_cases i
  · exact (h 0).add hb
  · change HasDerivWithinAt (fun s => x s 1)
      (v 1 - b t * v 3 + (x t 0 + b t) * v 3) I t
    rw [show v 1 - b t * v 3 + (x t 0 + b t) * v 3 = v 1 + x t 0 * v 3 by ring]
    exact h 1
  · change HasDerivWithinAt (fun s => x s 2 - x s 1 * e s)
      (v 2 - b t*v 4 - e t*(v 1 - b t*v 3) + (x t 0 + b t)*(v 4 - e t*v 3) +
        x t 1*(v 5-de)) I t
    convert (h 2).sub ((h 1).mul he) using 1
    change v 2 - b t*v 4 - e t*(v 1 - b t*v 3) + (x t 0 + b t)*(v 4 - e t*v 3) +
        x t 1*(v 5-de) =
      v 2 + x t 0*v 4 + x t 1*v 5 - ((v 1 + x t 0*v 3)*e t + x t 1*de)
    ring
  · exact h 3
  · change HasDerivWithinAt (fun s => x s 4 - x s 3 * e s)
      (v 4 - e t*v 3 + x t 3*(v 5-de)) I t
    convert (h 4).sub ((h 3).mul he) using 1
    change v 4 - e t*v 3 + x t 3*(v 5-de) = v 4 + x t 3*v 5 - (v 3*e t + x t 3*de)
    ring
  · exact (h 5).sub he

theorem moved_deriv {x : ℝ → Gp} {b e : ℝ → ℝ} {v : Gp} {db de t : ℝ} {I : Set ℝ}
    (hx : HasDerivWithinAt x (originalUpperBodyVelocity (x t) v) I t)
    (hb : HasDerivWithinAt b db I t) (he : HasDerivWithinAt e de I t) :
    HasDerivWithinAt (moved x b e)
      (originalUpperBodyVelocity (moved x b e t) (movedRate v (b t) (e t) db de)) I t :=
  left_deriv (originalUpperAffineInv (moving (x 0) (b 0) (e 0))) (moving_deriv hx hb he)

theorem mixed_rates {v : Gp} (h : v 3 = 1) (db de : ℝ) :
    movedRate v (v 1) (v 4) db de =
      ![v 0 + db,0,v 2 - v 1*v 4,1,0,v 5 - de] := by
  rw [movedRate,h]
  simp

#print axioms moving_eq
#print axioms moved_zero
#print axioms moved_comp
#print axioms moved_d
#print axioms left_deriv
#print axioms moving_deriv
#print axioms moved_deriv
#print axioms mixed_rates
end PaperII.SVChart
end

/-! I1539 and II1339–1360. The signed sampling increment multiplies
the body velocity and both derivatives of the moving gauge.
The gauge values themselves stay unchanged. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.SVChart

theorem movedRate_zero_gauge (v : Gp) : movedRate v 0 0 0 0 = v := by
  ext i
  fin_cases i <;> simp [movedRate]

theorem movedRate_smul (v : Gp) (b e db de d : ℝ) :
    movedRate (d • v) b e (d*db) (d*de) = d • movedRate v b e db de := by
  ext i
  fin_cases i <;> simp [movedRate] <;> ring

theorem mixed_rates_spaced {v : Gp} (h : v 3 = 1) (d db de : ℝ) :
    movedRate (d • v) (v 1) (v 4) (d*db) (d*de) =
      ![d*(v 0+db),0,d*(v 2-v 1*v 4),d,0,d*(v 5-de)] := by
  rw [movedRate_smul,mixed_rates h]
  ext i
  fin_cases i <;> simp

#print axioms movedRate_zero_gauge
#print axioms movedRate_smul
#print axioms mixed_rates_spaced
end PaperII.SVChart
end
