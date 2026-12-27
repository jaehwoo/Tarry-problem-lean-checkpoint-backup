import YAbsolute
import YJointClock

/-! Offsets in absolute output coordinates. The initial d value
contributes a drift to e and is included in the normalization. -/
noncomputable section
open Set PaperI PaperI.OriginalNets
open PaperII.DChart (Rel diagonalState RightMove)
open PaperII.AChart (Model AxisBounds)
open PaperII.AChart.Triangular
namespace PaperII.YChart

theorem origin_offset {z l x : Gp} {g : ℝ → Gp} {t τ u : ℝ} {i : Fin 6}
    (hl : l = move z τ)
    (hx : x = originalUpperAffineComp (originalUpperAffineComp l (g t)) (shearFrame (-u)))
    (hi : i = 4 ∨ i = 3) :
    x i = z i + offset g (z 3) t i := by
  rw [hx,hl,move_eq]
  rcases hi with rfl|rfl <;> simp [offset,originalUpperAffineComp,shearFrame]
  ring

theorem Portion.anchored {p : Gp} {f : ℝ → Gp} {s w B ε H U V W : ℝ}
    (hp : Portion p f s w B ε)
    (hB : 8 ≤ B) (hH : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W)
    (hε : ε ≤ 1) (hω : |w| ≤ H)
    (h₀ : H*|p 0| ≤ U) (h₁ : |p 1| ≤ B) (h₃ : H*|p 3| ≤ V) (h₅ : H*|p 5| ≤ W) :
    ∃ (g r : ℝ → Gp) (l : Gp), ‖l‖ ≤ B ∧
      Flow g (fun t => centralRate w (r t 0) (r t 1) (r t 3) (r t 5)) ∧
      ∀ t ∈ Icc (0:ℝ) 4,
        (∀ i, Rel ε (r t i) (p i)) ∧
        Inside H U V W (B^10) (f (s*t)) ∧
        (∀ i, i = 4 ∨ i = 3 → f (s*t) i = f 0 i + offset g (f 0 3) t i) ∧
        ∃ u : Gp, ‖u‖ ≤ B ∧ f (s*t) = originalUpperAffineComp (originalUpperAffineComp l (g t)) u := by
  obtain ⟨g,r,τ,l,hz,hl,hl',hg⟩ := hp
  have hsys : System g (fun t => w*r t 0) (fun t => w*r t 1)
      (fun t => w*r t 3) (fun t => w*r t 5) w := by
    intro t ht
    obtain ⟨hd,h2,h4,_⟩ := hg t ht
    have he : ![w*r t 0,w*r t 1,0,w*r t 3,w,w*r t 5] = w • r t := by
      ext i
      fin_cases i <;> simp [h2,h4]
    rw [he]
    exact hd
  have hbound (t : ℝ) (ht : t ∈ Icc (0:ℝ) 4) (i : Fin 6) :
      |w*r t i| ≤ 2*(H*|p i|) := by
    have hr := ((hg t ht).2.2.2.1 i).bound hε
    rw [abs_mul,mul_left_comm (2:ℝ)]
    exact mul_le_mul hω hr (abs_nonneg _) (by positivity)
  have hbox := physical_box hz hsys (by linarith : 1 ≤ B) hH hu hv hw hω (by
    intro t ht
    have h := hbound t ht
    refine ⟨(h 0).trans (by linarith only [h₀]),(h 1).trans ?_,
      (h 3).trans (by linarith only [h₃]),(h 5).trans (by linarith only [h₅])⟩
    linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ H by positivity)])
  refine ⟨g,r,l,hl,⟨hz,hsys⟩,?_⟩
  intro t ht
  obtain ⟨_,_,_,hr,hτ,hs,hf⟩ := hg t ht
  exact ⟨hr,hf.symm ▸ absolute_box hB hH hu hv hw hl hτ (hbox t ht),
    fun _ hi => origin_offset hl' hf hi,shearFrame (-τ t),hs,hf⟩

#print axioms origin_offset
#print axioms Portion.anchored
end PaperII.YChart
