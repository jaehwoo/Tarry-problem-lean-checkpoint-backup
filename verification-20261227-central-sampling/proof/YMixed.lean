import YMixRatio
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel diagonalState)
open PaperII.AChart (Model AxisBounds)
open PaperII.AChart.Triangular
open PaperII.AChart.Central
open scoped Classical
namespace PaperII.YChart

variable {B L H U V W σ w s ε : ℝ} {p : Gp}

theorem mixed_calibration (c : Control B L H U V W p) (hσ : σ*σ = 1)
    (hε : 0 < ε) (h1 : ε ≤ 1) (hb : B⁻¹ ≤ ε/2^24) {d₀ : ℝ} (hd₀ : |d₀| ≤ 1/2)
    (ha : U*V ≤ B^60*H) (hf : V*W ≤ L*H) :
    Calibrated B L H ε p σ d₀ .Me (σ*(H/(L*B^18))) 4 (H^51) := by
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
end PaperII.YChart

