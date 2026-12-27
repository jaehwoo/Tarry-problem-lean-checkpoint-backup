import SXVolume

/-! Characters on the nine prescribed diagonals at II1307–1405.
For Cd the parameter U is the exact starred displacement, while
for Me the parameter W is the maximum of the two endpoint widths. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.SRChart
open PaperII.SVChart (diagonalState)
def Model.first : Model → ℝ → ℝ → ℝ → ℝ
  | .Mf,H,_,_ => H
  | .Pf,H,_,W => H*W
  | .Cf,_,U,W => W*U
  | .Pa,H,_,_ => H^2
  | .Ce,H,U,W => H*U*W
  | .Me,H,_,W => H*W
  | .Le,H,U,_ => U*H
  | .Md,H,_,_ => H
  | .Cd,H,U,W => H*U*W

def Model.middle : Model → ℝ → ℝ → ℝ → ℝ
  | .Mf,_,_,_ => 1
  | .Pf,_,U,_ | .Cf,_,U,_ => U
  | .Pa,H,_,_ => H
  | .Ce,_,U,W => U*W
  | .Me,H,_,_ => H
  | .Le,H,_,_ => H
  | .Md,H,_,W => H*W
  | .Cd,H,_,W => H*W

def Model.third : Model → ℝ → ℝ → ℝ → ℝ
  | .Mf,H,_,_ | .Pf,H,_,_ | .Cf,H,_,_ => H
  | .Le,H,V,_ => H/V
  | _,_,_,W => W

def Model.gain : Model → ℝ → ℝ → ℝ → ℝ → ℝ
  | .Mf,H,_,_,_ => H^175
  | .Pf,H,_,_,W => H^151*W^80
  | .Cf,H,U,_,W => H^30*W^92*U^129
  | .Pa,H,_,_,_ => H^231
  | .Ce,H,U,_,W => H^80*U^157*W^100
  | .Me,H,_,_,_ => H^175
  | .Le,H,U,V,_ => H^143*U^80*V^17
  | .Md,H,_,_,W => H^175*W^24
  | .Cd,H,U,_,W => H^182*U^91*W^103

def Model.diag (c : Model) (H U V W : ℝ) : Fin 3 → ℝ :=
  ![c.first H U W,c.middle H U W,c.third H V W]

theorem gain_factor (c : Model) {H U V W : ℝ} (hH : 0 < H) (hU : 0 < U)
    (hV : 0 < V) (hW : 0 < W) :
    c.factor (c.first H U W) (c.middle H U W) (c.third H V W) = c.gain H U V W := by
  cases c <;> simp only [Model.factor,Model.first,Model.middle,Model.third,Model.gain,exponents,
    show (2:Fin 3) = Fin.succ (Fin.succ 0) by decide,
    show (1:Fin 3) = Fin.succ 0 by decide, Matrix.cons_val_succ, Matrix.cons_val_zero] <;>
    rw [div_eq_iff (by positivity)] <;> (try field_simp) <;> ring

attribute [local irreducible] volume Model.gain Model.factor
theorem dilated_det (c : Model) {H U V W : ℝ} (hH : 0 < H) (hU : 0 < U)
    (hV : 0 < V) (hW : 0 < W) (h : Fin c.m → Gp) :
    volume c (fun t => diagonalState (c.diag H U V W) (h t)) =
      c.gain H U V W * volume c h := by
  have hx : c.first H U W ≠ 0 := by cases c <;> simp only [Model.first] <;> positivity
  have hy : c.middle H U W ≠ 0 := by cases c <;> simp only [Model.middle] <;> positivity
  have hz : c.third H V W ≠ 0 := by cases c <;> simp only [Model.third] <;> positivity
  unfold Model.diag
  rw [volume_diag c hx hy hz h,gain_factor c hH hU hV hW]

#print axioms gain_factor
#print axioms dilated_det
end PaperII.SRChart
