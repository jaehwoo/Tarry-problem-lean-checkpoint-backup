import AClockLevel
import ACentralRates

/-! I1619, I1631 and II993, II1031. Keep the signed clock s and the
initial contribution τ₀ d to the original relative b coordinate. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
namespace PaperII.AChart.Triangular

variable {s A B D F M ε E τ : ℝ} {a b d f : ℝ → ℝ} {g : ℝ → Gp}

theorem e_clock (hs : s ≠ 0) (hg : Flow g (fun t => centralRate s (a t) (b t) (d t) (f t)))
    (hD : 0 ≤ D) (hsmall : 8*D*F ≤ 1)
    (h : ∀ t ∈ Icc (0:ℝ) 4, |s*d t| ≤ D ∧ |f t| ≤ F) :
    LevelClock (fun t => g t 4/s) (fun t => 1+g t 3*f t) := by
  refine ⟨by simp [hg.1],?_,?_⟩
  · intro t ht
    have hd := (hasDerivWithinAt_pi.mp (hg.2 t ht) 4).div_const s
    convert hd using 1
    change 1 + g t 3*f t = (s+g t 3*(s*f t))/s
    field_simp
    ring
  intro t ht
  have hd := hg.bound 3 hD (fun u hu => (h u hu).1) t ht
  rw [add_sub_cancel_left,abs_mul]
  exact (mul_le_mul hd (h t ht).2 (abs_nonneg _) (by positivity)).trans
    (by linarith only [hsmall])

theorem mixed_e_clock (hs : s ≠ 0) (hM : M ≠ 0) (hε : 0 < ε) (h1 : ε ≤ 1) (hE : 0 < E)
    (hg : Flow g (fun t => centralRate s (a t) (b t) (d t) (f t)))
    (h : ∀ t ∈ Icc (0:ℝ) 4, |M*d t| ≤ ε^2/(2048*E) ∧ |s*f t/M| ≤ E/2048) :
    LevelClock (fun t => g t 4/s) (fun t => 1+g t 3*f t) := by
  have ps := abs_pos.mpr hs
  have pM := abs_pos.mpr hM
  apply e_clock (D:=|s/M| *(ε^2/(2048*E))) (F:=|M/s| *(E/2048)) hs hg (by positivity)
  · rw [abs_div,abs_div]
    calc
      _ = ε^2/524288 := by field_simp; ring
      _ ≤ _ := by nlinarith only [hε,h1]
  intro t ht
  obtain ⟨hd,hf⟩ := h t ht
  constructor
  · rw [show s*d t = s/M*(M*d t) by field_simp; ring,abs_mul]
    exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)
  · rw [show f t = M/s*(s*f t/M) by field_simp; ring,abs_mul]
    exact mul_le_mul_of_nonneg_left hf (abs_nonneg _)

theorem original_b_clock (hs : s ≠ 0) (hB : B ≠ 0)
    (hg : Flow g (fun t => centralRate s (a t) (b t) (d t) (f t)))
    (hA : 0 ≤ A) (hsmall : (4*A+|τ|)*D ≤ |B|/4)
    (h : ∀ t ∈ Icc (0:ℝ) 4, |s*a t| ≤ A ∧ |d t| ≤ D ∧ |b t/B-1| ≤ 1/4) :
    LevelClock (fun t => (g t 1+τ*g t 3)/(s*B))
      (fun t => (b t+(g t 0+τ)*d t)/B) := by
  refine ⟨by simp [hg.1],?_,?_⟩
  · intro t ht
    have hd := hasDerivWithinAt_pi.mp (hg.2 t ht)
    convert ((hd 1).add ((hd 3).const_mul τ)).div_const (s*B) using 1
    change (b t+(g t 0+τ)*d t)/B = (s*b t+g t 0*(s*d t)+τ*(s*d t))/(s*B)
    field_simp
    ring
  intro t ht
  obtain ⟨_,hd,hb⟩ := h t ht
  have ha := hg.bound 0 hA (fun u hu => (h u hu).1) t ht
  have hc : |(g t 0+τ)*d t/B| ≤ 1/4 := by
    rw [abs_div,abs_mul,div_le_iff₀ (abs_pos.mpr hB)]
    have hu := (abs_add_le (g t 0) τ).trans (add_le_add ha (le_refl |τ|))
    exact (mul_le_mul hu hd (abs_nonneg _) (by positivity)).trans (by linarith only [hsmall])
  rw [add_div,add_sub_right_comm]
  exact (abs_add_le _ _).trans ((add_le_add hb hc).trans_eq (by norm_num))

#print axioms e_clock
#print axioms mixed_e_clock
#print axioms original_b_clock
end PaperII.AChart.Triangular
