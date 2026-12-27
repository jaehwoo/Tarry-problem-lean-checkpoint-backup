import TFlow
import DScaledFlow

/-! Pull back by the inverse signed diagonal before comparing the flow.
The same diagonal sends every normalized state back to the original node. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (diagonalState diagonal_deriv diagonalState_inverse_reverse)
namespace PaperII.FChart

def fInverse (x y w : ℝ) : Fin 3 → ℝ := fun i => ((![x,y,w] : Fin 3 → ℝ) i)⁻¹

theorem rescaled_velocity {x y w : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0)
    (α χ d : ℝ) :
    diagonalState (fInverse x y w) ![w*α,w*χ,0,w*d,0,w] =
      ![w*y/x*α,w^2/x*χ,0,w^2/y*d,0,1] := by
  ext i
  fin_cases i <;> simp [diagonalState,fInverse,hw] <;> field_simp <;> ring

theorem rescaled_flow (c : Model) (g : ℝ → Gp) (α χ d : ℝ → ℝ) (w : ℝ)
    {x y δ B : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hB : 1 ≤ B) (h0 : g 0 = 0)
    (hg : ∀ t ∈ Set.Icc (0:ℝ) 4, HasDerivWithinAt g
      (originalUpperBodyVelocity (g t) ![w*α t,w*χ t,0,w*d t,0,w]) (Set.Icc (0:ℝ) 4) t)
    (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 4, FlowBounds c δ B (w*y/x*α t) (w^2/x*χ t) (w^2/y*d t)) :
    ∃ h : Fin c.m → Gp, Close c δ B h ∧ ∀ i, diagonalState ![x,y,w] (h i) = g i.val := by
  let G := fun t => diagonalState (fInverse x y w) (g t)
  have hs : ∀ i, (![x,y,w] : Fin 3 → ℝ) i ≠ 0 := by
    intro i
    fin_cases i <;> simp [hx,hy,hw]
  have hn (i : Fin 3) : fInverse x y w i ≠ 0 := inv_ne_zero (hs i)
  have hG : G 0 = 0 := by
    ext i
    fin_cases i <;> simp [G,h0,diagonalState]
  have hv : FSystem G (fun t => w*y/x*α t) (fun t => w^2/x*χ t) (fun t => w^2/y*d t) := by
    intro t ht
    have hh := diagonal_deriv _ hn (hg t ht)
    rw [rescaled_velocity hx hy hw] at hh
    exact hh
  refine ⟨fun i => G i.val, normalized_flow c hδ hδ₁ hB hG hv hb,?_⟩
  exact fun i => diagonalState_inverse_reverse _ hs (g i.val)

#print axioms rescaled_velocity
#print axioms rescaled_flow
end PaperII.FChart
