import YRateClock
import YTimeWindow
noncomputable section
open Set PaperI PaperI.OriginalNets
open PaperII.DChart (Rel diagonalState RightMove)
open PaperII.AChart (Model AxisBounds)
open PaperII.AChart.Triangular
namespace PaperII.YChart

variable {w ε δ a q : ℝ} {g r : ℝ → Gp} {p : Gp} {i : Fin 6}

theorem d_step (hw : w ≠ 0) (hε : 0 < ε) (h1 : ε ≤ 1) (he : δ ≤ ε/2^24)
    (hg : Flow g (fun t => centralRate w (r t 0) (r t 1) (r t 3) (r t 5)))
    (hr : ∀ t ∈ Icc (0:ℝ) 4, ∀ j, Rel δ (r t j) (p j)) (hp : p 3 ≠ 0)
    {c : ℝ} (hc : c ∈ Icc (0:ℝ) 3) :
    ∃ t ∈ Icc (0:ℝ) 4, |t-c| ≤ ε/4096 ∧ g t 3 = w*p 3*c := by
  let ψ := fun t => g t 3/(w*p 3)
  let v := fun t => r t 3/p 3
  have hd : ∀ t ∈ Icc (0:ℝ) 4, HasDerivWithinAt ψ (v t) (Icc (0:ℝ) 4) t := by
    intro t ht
    convert (hasDerivWithinAt_pi.mp (hg.2 t ht) 3).div_const (w*p 3) using 1
    change r t 3/p 3 = w*r t 3/(w*p 3)
    field_simp
    ring
  have h : ∀ t ∈ Icc (0:ℝ) 4, |v t-1| ≤ ε/16384 := by
    intro t ht
    unfold v
    rw [div_sub_one hp,abs_div,div_le_iff₀ (abs_pos.mpr hp)]
    exact (show |r t 3-p 3| ≤ δ*|p 3| from hr t ht 3).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hε,he]) (abs_nonneg _))
  obtain ⟨t,ht,hc',he'⟩ := near_crossing hε h1 (by simp [ψ,hg.1]) hd h hc
  exact ⟨t,ht,hc',((div_eq_iff (mul_ne_zero hw hp)).mp he').trans (mul_comm _ _)⟩

def offset (g : ℝ → Gp) (a t : ℝ) (i : Fin 6) :=
  if i = 4 then g t 4 + a*g t 5 else g t 3

theorem choose_times (hw : w ≠ 0) (hε : 0 < ε) (h1 : ε ≤ 1) (hδ : 0 ≤ δ) (he : δ ≤ ε/2^24)
    (hg : Flow g (fun t => centralRate w (r t 0) (r t 1) (r t 3) (r t 5)))
    (hr : ∀ t ∈ Icc (0:ℝ) 4, ∀ j, Rel δ (r t j) (p j))
    (ha : |a| ≤ 1/2)
    (hc : (i = 4 ∧ q = w*(1+a*p 5) ∧ |p 5| ≤ 1/4 ∧ |w| * |p 3| * |p 5| ≤ ε/2^24) ∨
          (i = 3 ∧ q = w*p 3 ∧ p 3 ≠ 0)) :
    ∃ T : ℕ → ℝ, TimeGrid ε T ∧ ∀ j : ℕ, j ≤ 3 → offset g a (T j) i = q*j := by
  have pick (j : ℕ) : ∃ t : ℝ, (j = 0 → t = 0) ∧ (j ≤ 3 → t ∈ Icc (0:ℝ) 4 ∧
      |t-j| ≤ ε/4096 ∧ offset g a t i = q*j) := by
    by_cases hz : j = 0
    · subst j
      refine ⟨0,fun _ => rfl,fun _ => ?_⟩
      simp [offset,hg.1]
      positivity
    by_cases hj : j ≤ 3
    · have h : (j:ℝ) ∈ Icc (0:ℝ) 3 := ⟨Nat.cast_nonneg _,by exact_mod_cast hj⟩
      rcases hc with ⟨rfl,rfl,hf,hs⟩|⟨rfl,rfl,hp⟩
      · obtain ⟨t,ht,hn,hq⟩ := e_step hw hε h1 hδ he hg hr ha hf hs h
        exact ⟨t,fun h' => (hz h').elim,fun _ => ⟨ht,hn,by simpa [offset] using hq⟩⟩
      · obtain ⟨t,ht,hn,hq⟩ := d_step hw hε h1 he hg hr hp h
        exact ⟨t,fun h' => (hz h').elim,fun _ => ⟨ht,hn,by simpa [offset] using hq⟩⟩
    · exact ⟨0,fun _ => rfl,fun h => (hj h).elim⟩
  choose T h0 h using pick
  exact ⟨T,⟨h0 0 rfl,fun j hj => ⟨(h j hj).1,(h j hj).2.1⟩⟩,fun j hj => (h j hj).2.2⟩

#print axioms d_step
#print axioms choose_times
end PaperII.YChart
