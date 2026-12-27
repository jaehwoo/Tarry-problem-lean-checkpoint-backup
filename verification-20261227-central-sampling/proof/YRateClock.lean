import YInterpolation
noncomputable section
open Set PaperI PaperI.OriginalNets
open PaperII.DChart (Rel diagonalState RightMove)
open PaperII.AChart (Model AxisBounds)
open PaperII.AChart.Triangular
namespace PaperII.YChart

variable {w ε δ d f a : ℝ} {g r : ℝ → Gp} {p : Gp}

theorem mixed_speed {D X y : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ)
    (hfc : |a| ≤ 1/2) (hf : |f| ≤ 1/4)
    (hy : Rel δ y f) (h1 : δ ≤ 1)
    (hD : |D| ≤ 8*X) (hs : X*|f| ≤ ε/2^24) (he : δ ≤ ε/2^24) :
    |(1+D*y+a*y)/(1+a*f)-1| ≤ ε/16384 := by
  have hLo : 1/2 ≤ 1+a*f := by
    have u := (neg_le_abs (a*f)).trans (by
      rw [abs_mul]
      exact mul_le_mul hfc hf (abs_nonneg _) (by norm_num) : |a*f| ≤ 1/2*(1/4))
    linarith
  have hL : 0 < 1+a*f := by linarith
  have hA : |a*(y-f)| ≤ ε/2^24 := by
    rw [abs_mul]
    have h := mul_le_mul hfc (show |y-f| ≤ δ*|f| from hy) (abs_nonneg _) (by norm_num)
    linarith only [h,hδ,he,mul_le_mul_of_nonneg_left hf hδ]
  have hX : 0 ≤ 8*X := (abs_nonneg _).trans hD
  have hB : |D*y| ≤ 16*(ε/2^24) := by
    rw [abs_mul]
    exact (mul_le_mul hD (hy.bound h1) (abs_nonneg _) hX).trans (by linarith only [hs])
  rw [show (1+D*y+a*y)/(1+a*f)-1 = (D*y+a*(y-f))/(1+a*f) by field_simp;ring,
    abs_div,abs_of_pos hL,div_le_iff₀ hL]
  refine (abs_add_le _ _).trans ?_
  linarith only [hA,hB,hε,mul_le_mul_of_nonneg_left hLo hε.le]

theorem e_step (hw : w ≠ 0) (hε : 0 < ε) (h1 : ε ≤ 1)
    (hδ : 0 ≤ δ) (he : δ ≤ ε/2^24)
    (hg : Flow g (fun t => centralRate w (r t 0) (r t 1) (r t 3) (r t 5)))
    (hr : ∀ t ∈ Icc (0:ℝ) 4, ∀ j, Rel δ (r t j) (p j))
    (ha : |a| ≤ 1/2) (hf : |p 5| ≤ 1/4)
    (hs : |w| * |p 3| * |p 5| ≤ ε/2^24) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 3) :
    ∃ t ∈ Icc (0:ℝ) 4, |t-c| ≤ ε/4096 ∧
      g t 4 + a*g t 5 = w*(1+a*p 5)*c := by
  have hL : 0 < 1+a*p 5 := by
    have h := neg_le_abs (a*p 5)
    rw [abs_mul] at h
    linarith only [h,mul_le_mul ha hf (abs_nonneg _) (by norm_num)]
  let ψ := fun t => (g t 4+a*g t 5)/(w*(1+a*p 5))
  let v := fun t => (1+g t 3*r t 5+a*r t 5)/(1+a*p 5)
  have hd : ∀ t ∈ Icc (0:ℝ) 4, HasDerivWithinAt ψ (v t) (Icc (0:ℝ) 4) t := by
    intro t ht
    have h := hasDerivWithinAt_pi.mp (hg.2 t ht)
    convert ((h 4).add ((h 5).const_mul a)).div_const (w*(1+a*p 5)) using 1
    change (1+g t 3*r t 5+a*r t 5)/(1+a*p 5) =
      (w+g t 3*(w*r t 5)+a*(w*r t 5))/(w*(1+a*p 5))
    field_simp
    ring
  have hδ1 : δ ≤ 1 := by linarith only [he,h1]
  have hD := hg.bound 3 (R:=|w| *(2*|p 3|)) (by positivity)
    (fun t ht => by
      change |w*r t 3| ≤ _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((hr t ht 3).bound hδ1) (abs_nonneg _))
  have h : ∀ t ∈ Icc (0:ℝ) 4, |v t-1| ≤ ε/16384 := by
    intro t ht
    exact mixed_speed hε hδ ha hf (hr t ht 5) hδ1 ((hD t ht).trans_eq (by ring)) hs he
  obtain ⟨t,ht,hc',he'⟩ := near_crossing hε h1 (by simp [ψ,hg.1]) hd h hc
  exact ⟨t,ht,hc',((div_eq_iff (mul_ne_zero hw hL.ne')).mp he').trans (mul_comm _ _)⟩

#print axioms mixed_speed
#print axioms e_step
end PaperII.YChart
