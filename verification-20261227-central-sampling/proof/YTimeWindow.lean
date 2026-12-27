import YVelocity
noncomputable section
open Set PaperI PaperI.OriginalNets
open PaperII.DChart (Rel diagonalState RightMove)
open PaperII.AChart (Model AxisBounds)
open PaperII.AChart.Triangular
namespace PaperII.YChart

open PaperII.AChart (signedNodes asTuple)
open PaperII.DChart (diagonalState_inverse_reverse)

def TimeGrid (ε : ℝ) (T : ℕ → ℝ) :=
  T 0 = 0 ∧ ∀ j, j ≤ 3 → T j ∈ Icc (0:ℝ) 4 ∧ |T j - j| ≤ ε/4096

theorem shifted_window {g r : ℝ → Gp} {ε E : ℝ} {T : ℕ → ℝ} (m : Model)
    (hε : 0 < ε) (h1 : ε ≤ 1) (hE : 0 < E)
    (hg : Flow g r) (hr : RateWindow m ε E r) (hT : TimeGrid ε T) :
    PaperII.AChart.Window m ε E (fun i => g (T i.val)) := by
  have hf := hg.diagonal _ (trim_ne m (div_pos hε hE))
  have hs := hf.compare (constant_flow (field m)) (δ:=ε/2048) (by positivity)
    (by linarith only [h1]) hr (fun _ _ => field_le m)
  apply untrim m hε hE
  intro i j
  have hm : m.m ≤ 4 := by cases m <;> decide
  obtain ⟨ht,hδ⟩ := hT.2 i.val (by omega)
  have h := hs _ ht j
  have hu := model_deviation m ht (node m i) j
  rw [samples] at hu
  exact (abs_sub_le _ _ _).trans ((add_le_add h hu).trans
    (by linarith only [hδ,hε]))

theorem normalized_nodes (m : Model) {x y z : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (g : ℝ → Gp) (T : ℕ → ℝ) (l : Gp) :
    signedNodes m x y z (fun i => diagonalState (inverseAxes x y z) (g (T i.val))) l =
      fun i => originalUpperAffineComp l (g (T i.val)) := by
  have hs : ∀ i, (![x,y,z] : Fin 3 → ℝ) i ≠ 0 := by
    intro i
    fin_cases i <;> simp [hx,hy,hz]
  funext i
  exact congrArg (originalUpperAffineComp l) (diagonalState_inverse_reverse _ hs (g (T i.val)))

#print axioms shifted_window
#print axioms normalized_nodes
end PaperII.YChart
