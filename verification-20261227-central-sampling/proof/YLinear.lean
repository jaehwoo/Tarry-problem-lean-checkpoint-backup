import YCalibrated

noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel diagonalState)
open PaperII.AChart (Model AxisBounds)
open PaperII.AChart.Triangular
open PaperII.AChart.Central
open scoped Classical
namespace PaperII.YChart

variable {B L H U V W σ w s ε : ℝ} {p : Gp}

theorem linear_calibration (c : Control B L H U V W p) (hσ : σ*σ = 1)
    (hε : 0 < ε) (hb : B⁻¹ ≤ ε/2^24) (d₀ : ℝ)
    (hu : B^60*H ≤ U*V) (hf : V*W ≤ B^20*H) :
    Calibrated B L H ε p σ d₀ .Le (σ*GridSign (p 3)*(V/B^28)) 3 (H^37*U^24*V^11) := by
  have b : 1 ≤ B := by linarith [c.b]
  have hl := c.big
  have h := zero_lt_one.trans_le c.h
  have u := zero_lt_one.trans_le c.a.base
  have v := zero_lt_one.trans_le c.d.base
  have f := zero_lt_one.trans_le c.f.base
  obtain ⟨ha,hd⟩ := c.left ((mul_le_mul_of_nonneg_right c.threshold h.le).trans hu)
  obtain ⟨s,t,hq⟩ := d_spacing c.h (by positivity : 0 < B^28) c.d hd σ
  have hw : |σ*s| = s := by rw [abs_mul,sign_abs hσ,one_mul,abs_of_pos t.pos]
  have hw' := abs_pos.mp (hw.symm ▸ t.pos : 0 < |σ*s|)
  have ht : B^8 ≤ B^28 := pow_le_pow_right₀ b (by decide)
  have h8 := c.b.trans (le_self_pow₀ b (by decide : 8 ≠ 0))
  obtain ⟨hr,hs⟩ := t.fits c.b c.h ht
  have hx := t.axis (h8.trans ht) c.h hw (c.two_step (by decide))
  have hy := axis_rate c.a c.h ha hl
  have hz := axis_rate c.d c.h hd hl
  have a0 := hy.ne_zero (by positivity)
  have d0 := hz.ne_zero (by positivity)
  have hbig := large_ratio c.b c.h t hw ha hd c.d.base (by
    rw [← pow_add]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ b (by decide : 8+28 ≤ 60)) h.le).trans hu)
  have hsmall := small_ratio c.b c.h t c.d c.f hf (by rw [← pow_add])
  refine ⟨s,(σ*s)^2*p 0,σ*s,1/p 3,H,U,V,W,t.pos,hr,hs,h,u,v,f,?_,?_,?_,
    pay hl (by positivity),Or.inr ⟨rfl,hq.symm,d0⟩,?_⟩
  · have a := axis_two hl c.h c.a.base hx hy
    have k := axis_mul (by positivity) (by positivity) u.le h.le a hx
    rw [show L^2*L=L^3 by ring,show σ*s*p 0*(σ*s)=(σ*s)^2*p 0 by ring] at k
    exact widened hl (by positivity : 0 ≤ U*H) (by decide : 3 ≤ 10) k
  · exact axis_widen hx h.le (le_self_pow₀ (by linarith) (by decide))
  · have k := axis_inv (by positivity) hz
    rw [inv_div] at k
    exact axis_widen k (by positivity : 0 ≤ H/V) (le_self_pow₀ (by linarith) (by decide))
  intro r hrel
  apply central_linear (a:=fun t => r t 0) (b:=fun t => r t 1) (d:=fun t => r t 3)
    (f:=fun t => r t 5) hw' a0 d0 hε
  intro z hzt
  have h₀ := (hrel z hzt 1).bound c.be
  have h₁ := (hrel z hzt 5).bound c.be
  have he : B⁻¹ ≤ ε/2048 := by linarith
  refine ⟨relative_ratio (hrel z hzt 0) a0 hb hε,
    (small_div c.b hbig (h₀.trans (mul_le_mul_of_nonneg_left (c.up 1) (by norm_num)))).trans he,
    relative_ratio (hrel z hzt 3) d0 hb hε,?_⟩
  rw [abs_mul,abs_mul,hw]
  apply le_trans _ (hsmall.trans he)
  have hp := t.pos
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ s*|p 3| by positivity)]

#print axioms linear_calibration
end PaperII.YChart

