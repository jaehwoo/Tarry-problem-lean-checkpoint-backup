import YBClock
noncomputable section
open Set PaperI PaperI.OriginalNets
open PaperII.DChart (Rel diagonalState RightMove)
open PaperII.AChart (Model AxisBounds)
open PaperII.AChart.Triangular
namespace PaperII.YChart

variable {w ε δ a : ℝ} {g r : ℝ → Gp} {p : Gp}

theorem choose_b_times (hw : w ≠ 0) (hε : 0 < ε) (h1 : ε ≤ 1)
    (hδ : 0 ≤ δ) (he : δ ≤ ε/2^24)
    (hg : Flow g (fun t => centralRate w (r t 0) (r t 1) (r t 3) (r t 5)))
    (hr : ∀ t ∈ Icc (0:ℝ) 4, ∀ j, Rel δ (r t j) (p j))
    (hn : p 1+a*p 3 ≠ 0) (ha : |a*p 3| ≤ |p 1+a*p 3|/2)
    (hs : |w| * |p 0| * |p 3| ≤ ε/2^24 * |p 1+a*p 3|) :
    ∃ T : ℕ → ℝ, TimeGrid ε T ∧ ∀ j : ℕ, j ≤ 3 →
      g (T j) 1 + a*g (T j) 3 = w*(p 1+a*p 3)*j := by
  have pick (j : ℕ) : ∃ t : ℝ, (j = 0 → t = 0) ∧ (j ≤ 3 → t ∈ Icc (0:ℝ) 4 ∧
      |t-j| ≤ ε/4096 ∧ g t 1 + a*g t 3 = w*(p 1+a*p 3)*j) := by
    by_cases hz : j = 0
    · subst j
      refine ⟨0,fun _ => rfl,fun _ => ?_⟩
      simp [hg.1]
      positivity
    by_cases hj : j ≤ 3
    · have h : (j:ℝ) ∈ Icc (0:ℝ) 3 := ⟨Nat.cast_nonneg _,by exact_mod_cast hj⟩
      obtain ⟨t,ht,hn',hq⟩ := b_step hw hε h1 hδ he hg hr hn ha hs h
      exact ⟨t,fun h' => (hz h').elim,fun _ => ⟨ht,hn',hq⟩⟩
    · exact ⟨0,fun _ => rfl,fun h => (hj h).elim⟩
  choose T h0 h using pick
  exact ⟨T,⟨h0 0 rfl,fun j hj => ⟨(h j hj).1,(h j hj).2.1⟩⟩,fun j hj => (h j hj).2.2⟩

theorem b_offset (x : ℝ → Gp) (τ : ℝ → ℝ) (t : ℝ) :
    x t 1 = x 0 1 + (based x τ t 1+(x 0 0+τ 0)*based x τ t 3) := by
  have h := congrArg (fun y : Gp => y 1) (recover x τ t).symm
  rw [move_eq] at h
  exact h.trans (by simp [originalUpperAffineComp,shearFrame];ring)

#print axioms b_offset
#print axioms choose_b_times
end PaperII.YChart
