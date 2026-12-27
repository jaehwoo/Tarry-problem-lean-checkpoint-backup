import AStable

/-! The constant-rate triangular paths behind the six normalized tests.
The six entries are ordered A, C, Tx, D, Ty, Tz. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.AChart.Triangular

def field : Model → Gp
  | .Pa => ![2,0,0,0,1,0]
  | .Me => ![0,1,0,0,1,0]
  | .Le => ![1,0,0,1,1,0]
  | .Md => ![0,0,1,1,0,1]
  | .Ce | .Cd => ![1,0,0,1,0,1]

def path (v : Gp) (t : ℝ) : Gp :=
  ![t*v 0,t*v 1+t^2/2*(v 0*v 3),
    t*v 2+t^2/2*(v 0*v 4+v 1*v 5)+t^3/6*(v 0*v 3*v 5),
    t*v 3,t*v 4+t^2/2*(v 3*v 5),t*v 5]

def Flow (g r : ℝ → Gp) := g 0 = 0 ∧ ∀ t ∈ Set.Icc (0:ℝ) 4,
  HasDerivWithinAt g (originalUpperBodyVelocity (g t) (r t)) (Set.Icc (0:ℝ) 4) t

theorem constant_flow (v : Gp) : Flow (path v) (fun _ => v) := by
  constructor
  · ext i
    fin_cases i <;> simp [path]
  intro t _
  have h (x : ℝ) := (hasDerivAt_id' t).mul_const x
  have h₂ (x : ℝ) := (((hasDerivAt_id' t).pow 2).div_const 2).mul_const x
  have h₃ (x : ℝ) := (((hasDerivAt_id' t).pow 3).div_const 6).mul_const x
  apply HasDerivAt.hasDerivWithinAt
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [path,originalUpperBodyVelocity] using h (v 0)
  · convert (h (v 1)).add (h₂ (v 0*v 3)) using 1
    simp [path,originalUpperBodyVelocity]
    ring
  · convert ((h (v 2)).add (h₂ (v 0*v 4+v 1*v 5))).add (h₃ (v 0*v 3*v 5)) using 1
    simp [path,originalUpperBodyVelocity]
    ring
  · simpa [path,originalUpperBodyVelocity] using h (v 3)
  · convert (h (v 4)).add (h₂ (v 3*v 5)) using 1
    simp [path,originalUpperBodyVelocity]
    ring
  · simpa [path,originalUpperBodyVelocity] using h (v 5)

theorem field_le (m : Model) (j : Fin 6) : |field m j| ≤ 2 := by
  cases m <;> fin_cases j <;> norm_num [field]

theorem samples (m : Model) (i : Fin m.m) :
    path (field m) i.val = modelStates m i := by
  ext j
  cases m <;> fin_cases j <;>
    simp [path,field,modelStates,modelStatesQ,normalizedStateQ]
  ring

theorem node (m : Model) (i : Fin m.m) : (i.val:ℝ) ∈ Set.Icc (0:ℝ) 4 := by
  have h : m.m ≤ 5 := by cases m <;> decide
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast (show i.val ≤ 4 by omega)⟩

#print axioms constant_flow
#print axioms field_le
#print axioms samples
#print axioms node
end PaperII.AChart.Triangular
