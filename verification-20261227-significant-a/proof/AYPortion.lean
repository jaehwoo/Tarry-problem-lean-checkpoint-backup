import AYExtract
import AYWidths
import AFrozenPath

/-! I1611–1614 for each retained portion, including the relative path
before the gauge. The reference scales can be replaced by upper bounds
from the same slot, without discarding zero rates. -/
noncomputable section
open Set PaperI PaperI.OriginalNets
open PaperII.AChart.Triangular (Flow)
open PaperII.DChart (Rel)
namespace PaperII.YChart

theorem Portion.boxes {p : Gp} {f : ℝ → Gp} {s w B ε H U V W : ℝ}
    (hp : Portion p f s w B ε)
    (hB : 1 ≤ B) (hH : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W)
    (hε : ε ≤ 1) (hω : |w| ≤ H)
    (h₀ : H*|p 0| ≤ U) (h₁ : |p 1| ≤ B) (h₃ : H*|p 3| ≤ V) (h₅ : H*|p 5| ≤ W) :
    ∃ (g r : ℝ → Gp) (l : Gp), ‖l‖ ≤ B ∧
      Flow g (fun t => ![w*r t 0,w*r t 1,0,w*r t 3,w,w*r t 5]) ∧
      ∀ t ∈ Icc (0:ℝ) 4,
        (∀ i, Rel ε (r t i) (p i)) ∧
        Inside H U V W (512*B) (g t) ∧
        Inside H U V W (4*(512*B)^2) (originalUpperRelativeFrame (f 0) (f (s*t))) ∧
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
  have hbox := physical_box hz hsys hB hH hu hv hw hω (by
    intro t ht
    have h := hbound t ht
    refine ⟨(h 0).trans (by linarith only [h₀]),(h 1).trans ?_,
      (h 3).trans (by linarith only [h₃]),(h 5).trans (by linarith only [h₅])⟩
    linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ H by positivity)])
  refine ⟨g,r,l,hl,⟨hz,hsys⟩,?_⟩
  intro t ht
  obtain ⟨_,_,_,hr,hτ,hs,hf⟩ := hg t ht
  have hτ₀ : |τ 0| ≤ B := (hg 0 ⟨le_rfl,by norm_num⟩).2.2.2.2.1
  have hh : B ≤ 512*B := by linarith
  exact ⟨hr,hbox t ht,original_box (hB.trans hh) hH hu hv hw (hbox t ht)
    (hτ₀.trans hh) (hτ.trans hh) hl' hf,shearFrame (-τ t),hs,hf⟩

#print axioms Portion.boxes
end PaperII.YChart
