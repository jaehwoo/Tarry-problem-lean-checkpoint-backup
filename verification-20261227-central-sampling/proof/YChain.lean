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

theorem chain_calibration (c : Control B L H U V W p) (hσ : σ*σ = 1)
    (hε : 0 < ε) (hb : B⁻¹ ≤ ε/2^24) (d₀ : ℝ)
    (hu : B^20*H ≤ U*V) (hf : B^20*H ≤ V*W) :
    Calibrated B L H ε p σ d₀ .Ce (σ*GridSign (p 3)*(V/B^8)) 3 (U^29*V^43*W^27) := by
  have b : 1 ≤ B := by linarith [c.b]
  have hl := c.big
  have h := zero_lt_one.trans_le c.h
  have u := zero_lt_one.trans_le c.a.base
  have v := zero_lt_one.trans_le c.d.base
  have f := zero_lt_one.trans_le c.f.base
  obtain ⟨ha,hd⟩ := c.left hu
  have hF := (c.f.active c.b c.h (c.d.upper c.b c.h (c.up 3)) (hf.trans_eq (mul_comm _ _))).2
  obtain ⟨s,t,hq⟩ := d_spacing c.h (by positivity : 0 < B^8) c.d hd σ
  have hw : |σ*s| = s := by rw [abs_mul,sign_abs hσ,one_mul,abs_of_pos t.pos]
  have hw' := abs_pos.mp (hw.symm ▸ t.pos : 0 < |σ*s|)
  have ht : B^8 ≤ B^8 := pow_le_pow_right₀ b (by decide)
  have h8 := c.b.trans (le_self_pow₀ b (by decide : 8 ≠ 0))
  obtain ⟨hr,hs⟩ := t.fits c.b c.h ht
  have hx := t.axis (h8.trans ht) c.h hw (c.two_step (by decide))
  have hy := axis_rate c.a c.h ha hl
  have hz := axis_rate c.d c.h hd hl
  have a0 := hy.ne_zero (by positivity)
  have d0 := hz.ne_zero (by positivity)
  have hf' := axis_rate c.f c.h hF hl
  have f0 := hf'.ne_zero (by positivity)
  have h16 : B^8*B^8*H ≤ B^20*H := by
    rw [← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ b (by decide)) h.le
  have hbig := large_ratio c.b c.h t hw ha hd c.d.base (h16.trans hu)
  have hbig' := large_ratio c.b c.h t hw hd hF c.f.base (h16.trans hf)
  have ax := axis_two hl c.h c.a.base hx hy
  have ay := axis_two hl c.h c.d.base hx hz
  have az := axis_two hl c.h c.f.base hx hf'
  have ayz := axis_mul (by positivity) (by positivity) v.le f.le ay az
  have axyz := axis_mul (by positivity) (by positivity) u.le (mul_pos v f).le ax ayz
  rw [show L^2*(L^2*L^2)=L^6 by ring,← mul_assoc U,
    show σ*s*p 0*(σ*s*p 3*(σ*s*p 5))=(σ*s)^3*p 0*p 3*p 5 by ring] at axyz
  rw [show L^2*L^2=L^4 by ring,show σ*s*p 3*(σ*s*p 5)=(σ*s)^2*p 3*p 5 by ring] at ayz
  refine ⟨s,(σ*s)^3*p 0*p 3*p 5,(σ*s)^2*p 3*p 5,σ*s*p 5,U,V,V,W,t.pos,hr,hs,u,v,v,f,
    widened hl (by positivity : 0 ≤ U*V*W) (by decide : 6 ≤ 10) axyz,
    widened hl (by positivity : 0 ≤ V*W) (by decide : 4 ≤ 10) ayz,
    widened hl f.le (by decide : 2 ≤ 10) az,
    pay hl (by positivity),Or.inr ⟨rfl,hq.symm,d0⟩,?_⟩
  intro r hrel
  apply central_chain (a:=fun t => r t 0) (b:=fun t => r t 1) (d:=fun t => r t 3)
    (f:=fun t => r t 5) hw' a0 d0 f0 hε
  intro z hzt
  have h₀ := (hrel z hzt 1).bound c.be
  have he : B⁻¹ ≤ ε/2048 := by linarith
  exact ⟨relative_ratio (hrel z hzt 0) a0 hb hε,
    (small_div c.b hbig (h₀.trans (mul_le_mul_of_nonneg_left (c.up 1) (by norm_num)))).trans he,
    relative_ratio (hrel z hzt 3) d0 hb hε,
    (small_div c.b hbig' (by rw [abs_one];linarith : |(1:ℝ)| ≤ 2*B)).trans he,
    relative_ratio (hrel z hzt 5) f0 hb hε⟩

#print axioms chain_calibration
end PaperII.YChart

