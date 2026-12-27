import RQYCalibrated

noncomputable section
open PaperII.RChart
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.VChart (diagonalState)
open PaperII.RChart (Model AxisBounds)
open PaperII.RAChart.Triangular
open PaperII.RAChart.Central
open scoped Classical
namespace PaperII.RYChart

variable {B L H U V W σ w s ε : ℝ} {p : Gp}

theorem chain_calibration (c : Control B L H U V W p) (hσ : σ*σ = 1)
    (hε : 0 < ε) (hb : B⁻¹ ≤ ε/2^24) (d₀ : ℝ)
    (hu : B^20*H ≤ U*V) (hf : B^20*H ≤ V*W) :
    Calibrated B L H ε p σ d₀ .Ce (σ*GridSign (p 3)*(V/B^8)) 3 (U^47*V^90*W^53) := by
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
end PaperII.RYChart
end

noncomputable section
open PaperII.RChart
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.VChart (diagonalState)
open PaperII.RChart (Model AxisBounds)
open PaperII.RAChart.Triangular
open PaperII.RAChart.Central
open scoped Classical
namespace PaperII.RYChart

variable {B L H U V W σ w s ε : ℝ} {p : Gp}

theorem linear_calibration (c : Control B L H U V W p) (hσ : σ*σ = 1)
    (hε : 0 < ε) (hb : B⁻¹ ≤ ε/2^24) (d₀ : ℝ)
    (hu : B^60*H ≤ U*V) (hf : V*W ≤ B^20*H) :
    Calibrated B L H ε p σ d₀ .Le (σ*GridSign (p 3)*(V/B^28)) 3 (H^78*U^46*V^14) := by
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
end PaperII.RYChart
end

noncomputable section
open PaperII.RChart
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.VChart (diagonalState)
open PaperII.RChart (Model AxisBounds)
open PaperII.RAChart.Triangular
open PaperII.RAChart.Central
open scoped Classical
namespace PaperII.RYChart

variable {B L H U V W σ w s ε : ℝ} {p : Gp}

variable {M x y : ℝ}
theorem mixed_side (hh : 1 ≤ H) (hb : 8 ≤ B) (hl : 8 ≤ L) (hm : 1 ≤ M)
    (t : Step H (L*B^18) s) (hw : |w| = s)
    (hx : H*|x| ≤ 2*M) (hy : 1 ≤ B*|y|) :
    |w*x/(M/(L*B^8)*y)| ≤ B⁻¹ := by
  have b : 1 ≤ B := by linarith
  have h := zero_lt_one.trans_le hh
  have hp := pos_of_mul_pos_right (zero_lt_one.trans_le hy) (by linarith : 0 ≤ B)
  have hc : 8*B^2*B^8 ≤ B^18 := calc
    _ ≤ B*B^2*B^8 := by gcongr
    _ = B^11 := by ring
    _ ≤ _ := pow_le_pow_right₀ b (by decide)
  have hs := t.pos
  have hh' : s*|x| *B^2 ≤ M/(L*B^8) := by
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (show 0 < 8*H by positivity)
    calc
      _ = 8*B^2*B^8*(L*s*(H*|x|)) := by ring
      _ ≤ B^18*(L*s*(H*|x|)) := by gcongr
      _ = L*B^18*s*(H*|x|) := by ring
      _ ≤ (4*H)*(2*M) := mul_le_mul t.hi hx (by positivity) (by positivity)
      _ = _ := by ring
  rw [abs_div,abs_mul,hw,abs_mul,abs_of_pos (show 0 < M/(L*B^8) by positivity),
    ← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le b)
  calc
    _ = s*|x| *B^2 := by ring
    _ ≤ M/(L*B^8) := hh'
    _ ≤ M/(L*B^8)*(B*|y|) := le_mul_of_one_le_right (by positivity) hy
    _ = _ := by ring

theorem mixed_d (hh : 1 ≤ H) (hb : 8 ≤ B) (hl : 8 ≤ L) (hm : 1 ≤ M)
    (hε : 0 < ε) (he : B⁻¹ ≤ ε/2^24)
    (hx : H*|x| ≤ 2*V) (hr : M*V ≤ L*H) :
    |M/(L*B^8)*x| ≤ ε^2/(2048*1) := by
  have h := zero_lt_one.trans_le hh
  have b : 1 ≤ B := by linarith
  have e : 2*B^2 ≤ B^8 := by
    calc
      _ ≤ B*B^2 := by gcongr;linarith
      _ = B^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ b (by decide)
  rw [abs_mul,abs_of_pos (show 0 < M/(L*B^8) by positivity)]
  refine le_trans (b:=(B⁻¹)^2) ?_ ((pow_le_pow_left₀ (by positivity) he 2).trans ?_)
  · rw [inv_pow,← one_div,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    apply le_of_mul_le_mul_left _ h
    calc
      _ = M*(H*|x|)*B^2 := by ring
      _ ≤ M*(2*V)*B^2 := by gcongr
      _ = M*V*(2*B^2) := by ring
      _ ≤ L*H*B^8 := mul_le_mul hr e (by positivity) (by positivity)
      _ = _ := by ring
  · rw [div_pow]
    gcongr;norm_num

#print axioms mixed_side
#print axioms mixed_d
end PaperII.RYChart
end

noncomputable section
open PaperII.RChart
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.VChart (diagonalState)
open PaperII.RChart (Model AxisBounds)
open PaperII.RAChart.Triangular
open PaperII.RAChart.Central
open scoped Classical
namespace PaperII.RYChart

variable {B L H U V W σ w s ε : ℝ} {p : Gp}

theorem mixed_calibration (c : Control B L H U V W p) (hσ : σ*σ = 1)
    (hε : 0 < ε) (h1 : ε ≤ 1) (hb : B⁻¹ ≤ ε/2^24) {d₀ : ℝ} (hd₀ : |d₀| ≤ 1/2)
    (ha : U*V ≤ B^60*H) (hf : V*W ≤ L*H) :
    Calibrated B L H ε p σ d₀ .Me (σ*(H/(L*B^18))) 4 (H^100) := by
  have b₀ := c.b
  have b : 1 ≤ B := by linarith
  have hl := c.big
  have l : 1 ≤ L := by linarith
  have h := zero_lt_one.trans_le c.h
  let M := max U W
  let m := M/(L*B^8)
  have um : U ≤ M := le_max_left _ _
  have wm : W ≤ M := le_max_right _ _
  have hm := c.a.base.trans um
  have hV := c.d.base
  have mb : M*V ≤ L*H := by
    rcases le_total U W with hu|hu
    · rw [show M = W from max_eq_right hu,mul_comm]
      exact hf
    rw [show M = U from max_eq_left hu]
    exact ha.trans (mul_le_mul_of_nonneg_right c.l h.le)
  obtain ⟨s,t,hq⟩ := e_spacing c.h (by positivity : 0 < L*B^18) hd₀ c.small σ
  have hw : |σ*s| = s := by rw [abs_mul,sign_abs hσ,one_mul,abs_of_pos t.pos]
  have h8 := c.b.trans (le_self_pow₀ b (by decide : 8 ≠ 0))
  have h18 : B^8 ≤ L*B^18 := (pow_le_pow_right₀ b (by decide : 8 ≤ 18)).trans
    (le_mul_of_one_le_left (by positivity) l)
  obtain ⟨hr,hs⟩ := t.fits c.b c.h h18
  have h₁ : 2*(L*B^18) ≤ L^2 := by
    rw [mul_left_comm,sq]
    exact mul_le_mul_of_nonneg_left (c.two_step (by decide)) (by positivity)
  have h₂ : L*B^8 ≤ L^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by linarith [c.two_step (by decide : 8 ≤ 59), show 0 < B^8 from by positivity]) (by positivity)
  have hx := t.axis (h8.trans h18) c.h hw h₁
  have hM : AxisBounds (L^2) M m := by
    have hlow : 1 ≤ L*B^8 := one_le_mul_of_one_le_of_one_le l (one_le_pow₀ b)
    have hp := zero_lt_one.trans_le hlow
    unfold AxisBounds m
    rw [abs_of_pos (by positivity : 0 < M/(L*B^8))]
    constructor
    · exact (mul_div_cancel₀ M hp.ne').symm.le.trans
        (mul_le_mul_of_nonneg_right h₂ (by positivity))
    · exact (div_le_self (by positivity) hlow).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ l))
  have hβ : AxisBounds L 1 (p 1) := by
    rw [AxisBounds,mul_one]
    exact ⟨c.sig.trans (mul_le_mul_of_nonneg_right c.bl (abs_nonneg _)),(c.up _).trans c.bl⟩
  have hxm := axis_mul (by positivity) (by positivity) h.le (by positivity) hx hM
  have hxmβ := axis_mul (by positivity) (by positivity) (by positivity) zero_le_one hxm hβ
  rw [mul_one,show L^2*L^2*L=L^5 by ring] at hxmβ
  have hsmall := small_ratio c.b c.h t c.d c.f hf (by
    rw [mul_comm _ L]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ b (by decide)) (by positivity))
  have m0 : 0 < m := by unfold m;positivity
  have b1 := hβ.ne_zero one_pos
  refine ⟨s,σ*s*m*p 1,σ*s,m,H,M,V,M,t.pos,hr,hs,h,by positivity,by positivity,by positivity,
    widened hl (by positivity : 0 ≤ H*M) (by decide : 5 ≤ 10) hxmβ,
    widened hl h.le (by decide : 2 ≤ 10) hx,
    widened hl (by positivity : 0 ≤ M) (by decide : 2 ≤ 10) hM,
    pay hl (by positivity),Or.inl ⟨rfl,hq.symm,c.small,?_⟩,?_⟩
  · rw [hw]
    linarith only [hsmall,hb,show 0 < B⁻¹ by positivity]
  intro r hrel
  apply central_mixed (a:=fun t => r t 0) (b:=fun t => r t 1) (d:=fun t => r t 3)
    (f:=fun t => r t 5) (abs_pos.mp (hw.symm ▸ t.pos : 0 < |σ*s|)) b1 m0.ne' hε one_pos
  intro z hzt
  have hside (j : Fin 6) {D : ℝ} (hw : Width H D (p j)) :
      H*|r z j| ≤ 2*D := calc
    _ ≤ H*(2*|p j|) := mul_le_mul_of_nonneg_left ((hrel z hzt j).bound c.be) h.le
    _ ≤ _ := by linarith only [hw.low]
  have small : B⁻¹ ≤ 1/2048 := by linarith only [h1,hb]
  refine ⟨(mixed_side c.h b₀ hl hm t hw ((hside 0 c.a).trans (by linarith)) c.sig).trans small,
    relative_ratio (hrel z hzt 1) b1 hb hε,
    mixed_d c.h b₀ hl hm hε hb (hside 3 c.d) mb,?_⟩
  have hlast := mixed_side c.h b₀ hl hm t hw ((hside 5 c.f).trans (by linarith))
    (show 1 ≤ B*|(1:ℝ)| by simpa using b)
  rw [mul_one] at hlast
  exact hlast.trans small

#print axioms mixed_calibration
end PaperII.RYChart
end
