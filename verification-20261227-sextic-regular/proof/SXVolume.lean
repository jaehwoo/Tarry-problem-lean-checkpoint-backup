import SXMinor
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.SVChart (diagonalState)
namespace PaperII.SRChart

def volume (c : Model) (h : Fin c.m → Gp) : ℝ := (minorMatrix c h).det

theorem volume_diag (c : Model) {x y z : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : Fin c.m → Gp) :
    volume c (fun t => diagonalState ![x,y,z] (h t)) = c.factor x y z * volume c h :=
  by cases c <;> unfold volume <;> rw [character _ hx hy hz h]

theorem volume_minor (c : Model) (h : Fin c.m → Gp) {Δ : ℝ}
    (hl : Δ ≤ |volume c h|) : Minor 6 Δ (asTuple c h) := minor_of_det c h hl
#print axioms volume_diag
#print axioms volume_minor
end PaperII.SRChart
