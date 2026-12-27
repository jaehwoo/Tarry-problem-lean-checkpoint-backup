import DFlow
import DLeftData

/-! The zero x weight of the terminal minor permits projection before
comparison. Only the two L certificates can forget independent translations. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.DChart

def active (c : Cert) (z : Gp) : Gp :=
  if c = .P4 then ![0,0,0,z 3,z 4,z 5] else z

def coarse (r : Row) (H V W : ℝ) : Fin 3 → ℝ :=
  ![r.sx H V W,r.sy H W,r.sz H W]

def scaled (r : Row) (H V W : ℝ) (s : Fin 3 → ℝ) (z : Gp) : Gp :=
  diagonalState (fun i => (s i)⁻¹)
    (diagonalState (fun i => (coarse r H V W i)⁻¹) (active r.cert z))

theorem coarse_ne (r : Row) {H V W : ℝ} (hH : 0 < H) (hV : 0 < V) (hW : 0 < W) :
    ∀ i, coarse r H V W i ≠ 0 := by
  obtain ⟨hx,hy,hz,_⟩ := r.scale_pos hH hV hW
  intro i
  fin_cases i
  · exact hx.ne'
  · exact hy.ne'
  · exact hz.ne'

theorem active_deriv (c : Cert) {x : ℝ → Gp} {v : Gp} {t : ℝ} {I : Set ℝ}
    (hx : HasDerivWithinAt x (originalUpperBodyVelocity (x t) v) I t) :
    HasDerivWithinAt (fun y => active c (x y))
      (originalUpperBodyVelocity (active c (x t)) (active c v)) I t := by
  by_cases hc : c = .P4
  · apply hasDerivWithinAt_pi.mpr
    intro j
    fin_cases j
    · simpa [active,hc,originalUpperBodyVelocity] using hasDerivWithinAt_const t I (0:ℝ)
    · simpa [active,hc,originalUpperBodyVelocity] using hasDerivWithinAt_const t I (0:ℝ)
    · simpa [active,hc,originalUpperBodyVelocity] using hasDerivWithinAt_const t I (0:ℝ)
    · simpa [active,hc,originalUpperBodyVelocity] using hasDerivWithinAt_pi.mp hx 3
    · simpa [active,hc,originalUpperBodyVelocity] using hasDerivWithinAt_pi.mp hx 4
    · simpa [active,hc,originalUpperBodyVelocity] using hasDerivWithinAt_pi.mp hx 5
  · simpa [active,hc] using hx

theorem diagonal_deriv (s : Fin 3 → ℝ) (hs : ∀ i, s i ≠ 0)
    {x : ℝ → Gp} {v : Gp} {t : ℝ} {I : Set ℝ}
    (hx : HasDerivWithinAt x (originalUpperBodyVelocity (x t) v) I t) :
    HasDerivWithinAt (fun y => diagonalState s (x y))
      (originalUpperBodyVelocity (diagonalState s (x t)) (diagonalState s v)) I t := by
  apply hasDerivWithinAt_pi.mpr
  intro j
  have hd := hasDerivWithinAt_pi.mp hx j
  fin_cases j
  · exact hd.const_mul (s 0 / s 1)
  · convert hd.const_mul (s 0 / s 2) using 1;
      simp [diagonalState,originalUpperBodyVelocity]; field_simp [hs]; ring
  · convert hd.const_mul (s 0) using 1;
      simp [diagonalState,originalUpperBodyVelocity]; field_simp [hs]; ring
  · exact hd.const_mul (s 1 / s 2)
  · convert hd.const_mul (s 1) using 1;
      simp [diagonalState,originalUpperBodyVelocity]; field_simp [hs]; ring
  · exact hd.const_mul (s 2)

open scoped Classical in
def completeNodes (c : Cert) (z : Fin c.m → Gp) (i : Fin c.m) (j : Fin 6) : ℝ :=
  if keep c j then z i j else modelStates c i j

theorem fill_linear (c : Cert) (a b : Fin 3 → ℝ) (z : Fin c.m → Gp) :
    LinearAgreement c (fun i => diagonalState a (diagonalState b (z i)))
      (fun i => diagonalState a (diagonalState b (completeNodes c z i))) := by
  by_cases hc : c = .L4 ∨ c = .L5
  · refine Or.inr ⟨hc,fun i => ?_⟩
    simp [diagonalState,completeNodes,keep]
  · have he : completeNodes c z = z := by
      funext i j
      exact if_pos (show keep c j from Or.inr (Or.inr (Or.inr (not_or.mp hc))))
    rw [he]
    exact Or.inl rfl

#print axioms coarse_ne
#print axioms active_deriv
#print axioms diagonal_deriv
#print axioms fill_linear
end PaperII.DChart
