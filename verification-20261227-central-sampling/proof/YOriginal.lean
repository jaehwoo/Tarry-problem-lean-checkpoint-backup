import YTimeWindow
noncomputable section
open Set PaperI PaperI.OriginalNets
open PaperII.DChart (Rel diagonalState RightMove)
open PaperII.AChart (Model AxisBounds)
open PaperII.AChart.Triangular
namespace PaperII.YChart


def picked (m : Model) (f : ℝ → Gp) (s : ℝ) (T : ℕ → ℝ) : Tuple (m.m-1) :=
  Fin.cases 0 (fun j => f (s*T (j.val+1)))

theorem picked_window (m : Model) {K H s σ ε : ℝ} {f : ℝ → Gp} {J : CoefficientSpace 4}
    {T : ℕ → ℝ} (hf : YTrace K H J σ f) (hs : 0 < s) (h4 : s*4 ≤ H/2) (hT : TimeGrid ε T) :
    Window K J (picked m f s T) := by
  intro i
  refine Fin.cases ?_ ?_ i
  · change ∀ α, |originalUpperCoefficientPullback J 0 α| ≤ 2*K
    rw [PaperII.DChart.at_zero]
    exact hf.fixed
  intro j
  have hm : m.m ≤ 4 := by cases m <;> decide
  have h := (hT.2 (j.val+1) (by omega)).1
  exact hf.window _ ⟨mul_nonneg hs.le h.1,(mul_le_mul_of_nonneg_left h.2 hs.le).trans h4⟩

theorem picked_moves (m : Model) {s R B ε : ℝ} {f g : ℝ → Gp} {l : Gp} {T : ℕ → ℝ}
    (hT : TimeGrid ε T) (h0 : g 0 = 0) (hR : R ≤ B) (hl : ‖l‖ ≤ R)
    (hr : ∀ t ∈ Icc (0:ℝ) 4, ∃ u : Gp, ‖u‖ ≤ R ∧
      f (s*t) = originalUpperAffineComp (originalUpperAffineComp l (g t)) u) :
    ∀ i, RightMove B (picked m f s T i) (originalUpperAffineComp l (g (T i.val))) := by
  intro i
  refine Fin.cases ?_ ?_ i
  · refine Or.inr ⟨l,?_,hl.trans hR⟩
    change originalUpperAffineComp l (g (T 0)) = originalUpperAffineComp 0 l
    rw [hT.1,h0]
    funext j
    fin_cases j <;> simp [originalUpperAffineComp]
  intro j
  have hm : m.m ≤ 4 := by cases m <;> decide
  obtain ⟨u,hu,he⟩ := hr _ (hT.2 (j.val+1) (by omega)).1
  exact Or.inl ⟨u,he,hu.trans hR⟩

#print axioms picked_window
#print axioms picked_moves
end PaperII.YChart
