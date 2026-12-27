import YJointClock
noncomputable section
open Set PaperI PaperI.OriginalNets
open PaperII.DChart (Rel diagonalState RightMove)
open PaperII.AChart (Model AxisBounds)
open PaperII.AChart.Triangular
namespace PaperII.YChart

variable {w ε δ a : ℝ} {g r : ℝ → Gp} {p : Gp}

theorem b_speed {β u v D X d : ℝ}
    (hε : 0 < ε) (hδ : 0 ≤ δ) (h1 : δ ≤ 1) (he : δ ≤ ε/2^24)
    (hu : Rel δ u β) (hv : Rel δ v d)
    (hD : |D| ≤ 8*X)
    (hn : β+a*d ≠ 0) (ha : |a*d| ≤ |β+a*d|/2)
    (hs : X*|d| ≤ ε/2^24 * |β+a*d|) :
    |(u+D*v+a*v)/(β+a*d)-1| ≤ ε/16384 := by
  have hβ : |β| ≤ 2*|β+a*d| := by
    have h := abs_sub (β+a*d) (a*d)
    rw [add_sub_cancel_right] at h
    linarith only [ha,h,abs_nonneg (β+a*d)]
  have hu' : |u-β| ≤ δ*(2*|β+a*d|) :=
    (show |u-β| ≤ δ*|β| from hu).trans (mul_le_mul_of_nonneg_left hβ hδ)
  have hv' : |a*(v-d)| ≤ δ*(|β+a*d|/2) := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (show |v-d| ≤ δ*|d| from hv) (abs_nonneg _)).trans ?_
    rw [mul_left_comm,← abs_mul]
    exact mul_le_mul_of_nonneg_left ha hδ
  have hD' : |D*v| ≤ 16*(ε/2^24 * |β+a*d|) := by
    rw [abs_mul]
    exact (mul_le_mul hD (hv.bound h1) (abs_nonneg _)
      ((abs_nonneg _).trans hD)).trans (by linarith only [hs])
  rw [div_sub_one hn,abs_div,div_le_iff₀ (abs_pos.mpr hn),
    show u+D*v+a*v-(β+a*d) = (u-β)+D*v+a*(v-d) by ring]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  linarith only [hu',hv',hD',mul_le_mul_of_nonneg_right he (abs_nonneg (β+a*d)),
    mul_nonneg hε.le (abs_nonneg (β+a*d))]

theorem b_step (hw : w ≠ 0) (hε : 0 < ε) (h1 : ε ≤ 1)
    (hδ : 0 ≤ δ) (he : δ ≤ ε/2^24)
    (hg : Flow g (fun t => centralRate w (r t 0) (r t 1) (r t 3) (r t 5)))
    (hr : ∀ t ∈ Icc (0:ℝ) 4, ∀ j, Rel δ (r t j) (p j))
    (hn : p 1+a*p 3 ≠ 0) (ha : |a*p 3| ≤ |p 1+a*p 3|/2)
    (hs : |w| * |p 0| * |p 3| ≤ ε/2^24 * |p 1+a*p 3|) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 3) :
    ∃ t ∈ Icc (0:ℝ) 4, |t-c| ≤ ε/4096 ∧
      g t 1 + a*g t 3 = w*(p 1+a*p 3)*c := by
  let ψ := fun t => (g t 1+a*g t 3)/(w*(p 1+a*p 3))
  let v := fun t => (r t 1+g t 0*r t 3+a*r t 3)/(p 1+a*p 3)
  have hd : ∀ t ∈ Icc (0:ℝ) 4, HasDerivWithinAt ψ (v t) (Icc (0:ℝ) 4) t := by
    intro t ht
    have h := hasDerivWithinAt_pi.mp (hg.2 t ht)
    convert ((h 1).add ((h 3).const_mul a)).div_const (w*(p 1+a*p 3)) using 1
    change (r t 1+g t 0*r t 3+a*r t 3)/(p 1+a*p 3) =
      (w*r t 1+g t 0*(w*r t 3)+a*(w*r t 3))/(w*(p 1+a*p 3))
    field_simp
    ring
  have hδ1 : δ ≤ 1 := by linarith only [he,h1]
  have hD := hg.bound 0 (R:=|w| *(2*|p 0|)) (by positivity)
    (fun t ht => by
      change |w*r t 0| ≤ _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((hr t ht 0).bound hδ1) (abs_nonneg _))
  have h : ∀ t ∈ Icc (0:ℝ) 4, |v t-1| ≤ ε/16384 := by
    intro t ht
    exact b_speed hε hδ hδ1 he (hr t ht 1) (hr t ht 3)
      ((hD t ht).trans_eq (by ring)) hn ha hs
  obtain ⟨t,ht,hc',he'⟩ := near_crossing hε h1 (by simp [ψ,hg.1]) hd h hc
  exact ⟨t,ht,hc',((div_eq_iff (mul_ne_zero hw hn)).mp he').trans (mul_comm _ _)⟩

#print axioms b_speed
#print axioms b_step
end PaperII.YChart
