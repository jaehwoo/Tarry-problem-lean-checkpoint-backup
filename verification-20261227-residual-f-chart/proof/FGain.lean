import FScale
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.FChart
open PaperII.DChart (inputIndex inputEquiv inputEquiv_apply diagonalState)
attribute [local irreducible] inputIndex inputEquiv literalRows modelStatesQ
def Model.first : Model → ℝ → ℝ → ℝ → ℝ → ℝ
  | .M5, H, _, _, _ => H
  | .P4, H, _, v, _ => H*v
  | .C5, H, U, _, _ => H*U
  | .C4, _, U, _, r => r*U

def Model.middle : Model → ℝ → ℝ
  | .M5, _ => 1
  | _, U => U

def Model.diag (c : Model) (H U v r : ℝ) : Fin 3 → ℝ :=
  ![c.first H U v r,c.middle U,H]

def Model.gain : Model → ℝ → ℝ → ℝ → ℝ → ℝ
  | .M5, H, _, _, _ => H^55
  | .P4, H, _, v, _ => H^35*v^31
  | .C5, H, U, _, _ => H^54*U^14
  | .C4, H, U, _, r => H^6*r^29*U^35

theorem gain_factor (c : Model) {H U v r : ℝ} (hH : 0 < H) (hU : 0 < U)
    (hv : 0 < v) (hr : 0 < r) :
    c.factor (c.first H U v r) (c.middle U) H =
      c.gain H U v r := by
  cases c <;> simp only [Model.factor,Model.first,Model.middle,Model.gain,exponents,
    show (2:Fin 3) = Fin.succ (Fin.succ 0) by decide,
    show (1:Fin 3) = Fin.succ 0 by decide, Matrix.cons_val_succ, Matrix.cons_val_zero] <;>
    rw [div_eq_iff (by positivity)] <;> ring

attribute [local irreducible] minorMatrix Model.gain Model.factor
theorem dilated_det (c : Model) {H U v r : ℝ} (hH : 0 < H) (hU : 0 < U)
    (hv : 0 < v) (hr : 0 < r) (h : Fin c.m → Gp) :
    (minorMatrix c (fun t => diagonalState ![c.first H U v r,c.middle U,H] (h t))).det =
      c.gain H U v r * (minorMatrix c h).det := by
  have hx : c.first H U v r ≠ 0 := by cases c <;> simp only [Model.first] <;> positivity
  have hy : c.middle U ≠ 0 := by cases c <;> simp only [Model.middle] <;> positivity
  exact (character c hx hy hH.ne' h).trans (congrArg (fun z => z * (minorMatrix c h).det)
    (gain_factor c hH hU hv hr))

#print axioms gain_factor
#print axioms dilated_det
end PaperII.FChart
