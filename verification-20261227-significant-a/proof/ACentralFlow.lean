import APathBound
import AFlowWindow

/-! II987–1037. From normalized rates to the actual samples of a
triangular path. The hypotheses here concern the six rates, the
dilation lengths, and bounded right moves. They do not assume a
sampling determinant. The nontriangular error in the coordinate
interchange is outside this result. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (diagonalState diagonalState_inverse_reverse RightMove)
namespace PaperII.AChart.Triangular

def RateWindow (m : Model) (ε E : ℝ) (r : ℝ → Gp) :=
  ∀ t ∈ Set.Icc (0:ℝ) 4, ∀ i, |diagonalState (trim m (ε/E)) (r t) i-field m i| ≤ ε/2048

theorem flow_window (m : Model) {ε E : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1) (hE : 0 < E)
    {g r : ℝ → Gp} (hg : Flow g r) (hr : RateWindow m ε E r) :
    Window m ε E (fun i => g i.val) := by
  have hf := hg.diagonal _ (trim_ne m (div_pos hε hE))
  have hs := hf.compare (constant_flow (field m)) (δ:=ε/2048) (by positivity)
    (by linarith only [h1]) hr (fun _ _ => field_le m)
  apply untrim m hε hE
  intro i j
  have h := hs _ (node m i) j
  rw [samples] at h
  exact h.trans (by linarith only [hε])

def inverseAxes (x y z : ℝ) : Fin 3 → ℝ := fun j => ((![x,y,z] : Fin 3 → ℝ) j)⁻¹

def pathNodes (m : Model) (g : ℝ → Gp) (l : Gp) : Tuple (m.m-1) :=
  fun i => originalUpperAffineComp l (g i.val)

theorem flow_sampling (a : ℕ) :
    ∃ (k : Model → ℕ) (n : ℕ), ∀ P β : ℝ, 2 ≤ P → (n:ℝ) ≤ β →
    ∀ (m : Model) (H U V W B E x y z Δ : ℝ) (g r : ℝ → Gp) (l : Gp),
      0 < H → 0 < U → 0 < V → 0 < W → 1 ≤ B → 0 < E →
      AxisBounds B (m.first H U W) x → AxisBounds B (m.middle H U W) y →
      AxisBounds B (m.third H V W) z → Flow g r →
      RateWindow m (P^(k m))⁻¹ E (fun t => diagonalState (inverseAxes x y z) (r t)) →
      Δ*2^42*B^190 ≤ m.gain H U V W →
      Minor 4 Δ (pathNodes m g l) ∧
      ∀ p : Tuple (m.m-1), (∀ i, RightMove (P^a) (p i) (pathNodes m g l i)) →
        Alternative 4 P Δ β p := by
  obtain ⟨k,n,hn⟩ := stable_sampling a
  refine ⟨k,n,?_⟩
  intro P β hP hβ m H U V W B E x y z Δ g r l hH hU hV hW hB hE hx hy hz hg hr hΔ
  obtain ⟨hx',hy',hz',_⟩ := signed_threshold m hH hU hV hW hB hx hy hz hΔ
  have hs : ∀ i, (![x,y,z] : Fin 3 → ℝ) i ≠ 0 := by
    intro i
    fin_cases i <;> simp [hx',hy',hz']
  have hnorm := hg.diagonal (inverseAxes x y z) (fun i => inv_ne_zero (hs i))
  have h0 : 0 < P := by linarith
  have hw := flow_window m (ε:=(P^(k m))⁻¹) (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [hP]))) hE hnorm hr
  let h : Fin m.m → Gp := fun i => diagonalState (inverseAxes x y z) (g i.val)
  have he : signedNodes m x y z h l = pathNodes m g l := by
    funext i
    exact congrArg (originalUpperAffineComp l) (diagonalState_inverse_reverse _ hs (g i.val))
  rw [← he]
  exact hn P β hP hβ m H U V W B E x y z Δ h l hH hU hV hW hB hE hx hy hz hw hΔ

#print axioms flow_window
#print axioms flow_sampling
end PaperII.AChart.Triangular
