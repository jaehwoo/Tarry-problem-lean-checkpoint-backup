import SXSigned
import SXTCalibrate
import TRescale

/-! I1569 and II1362–1366, II1388–1392. Restrict the degree-independent signed flow
comparison to the four actual sample times for each sextic test. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperII.SRChart
open PaperII.SVChart (diagonalState)
open PaperII.FChart (FlowBounds)
namespace PaperII.SFChart

theorem test_length (c : Test) : c.cert.m = 4 := by cases c <;> rfl

theorem flow_length (c : Test) : c.cert.m ≤ c.flow.m := by cases c <;> decide

theorem close_nodes (c : Test) {δ B : ℝ} {u : Fin c.flow.m → Gp}
    (h : FChart.Close c.flow δ B u) :
    Close c.cert δ B (fun i => u (Fin.castLE (flow_length c) i)) := by
  cases c with
  | mixed =>
    exact ⟨fun t => h.1 (Fin.castLE (flow_length .mixed) t),
           fun t => h.2 (Fin.castLE (flow_length .mixed) t)⟩
  | ordered => exact h
  | cubic => exact h

theorem rescaled_flow (c : Test) (g : ℝ → Gp) (α χ d : ℝ → ℝ) (w : ℝ)
    {x y δ B : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hB : 1 ≤ B) (h0 : g 0 = 0)
    (hg : ∀ t ∈ Set.Icc (0:ℝ) 4, HasDerivWithinAt g
      (originalUpperBodyVelocity (g t) ![w*α t,w*χ t,0,w*d t,0,w]) (Set.Icc (0:ℝ) 4) t)
    (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 4, FlowBounds c.flow δ B (w*y/x*α t) (w^2/x*χ t) (w^2/y*d t)) :
    ∃ h : Fin c.cert.m → Gp, Close c.cert δ B h ∧
      ∀ i, diagonalState ![x,y,w] (h i) = g i.val := by
  obtain ⟨z,hz,hg'⟩ := FChart.rescaled_flow c.flow g α χ d w hδ hδ₁ hB h0 hg hx hy hw hb
  exact ⟨_, close_nodes c hz,fun i => hg' (Fin.castLE (flow_length c) i)⟩

#print axioms test_length
#print axioms flow_length
#print axioms close_nodes
#print axioms rescaled_flow
end PaperII.SFChart
