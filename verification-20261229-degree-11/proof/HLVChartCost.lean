import HLVChartData

/-! II1592–1632. The third argument V is the first displacement band,
hence V = uw in the last row. H, V, W are positive. -/
noncomputable section
namespace PaperII.LVChart.Row

def sx (r : Row) (H V W : ℝ) : ℝ := match r with
  | shear => H^2 | shearQ => H^2*W | terminal => 1 | terminalQ => H*V*W
  | mixed => H | mixedL => H*V | mixedR => H | mixedQ => H*V*W | mixedSmall => H*V

def sy (r : Row) (H W : ℝ) : ℝ := match r with
  | shear | mixed | mixedL => H
  | terminal => H^2
  | _ => H*W

def sz (r : Row) (H W : ℝ) : ℝ := match r with
  | shear | mixed | mixedL => 1
  | terminal => H
  | _ => W

def gain (r : Row) (H V W : ℝ) : ℝ := match r with
  | shear => H^1743
  | shearQ => H^1821*W^689
  | terminal => H^1726
  | terminalQ => H^995*V^566*W^949
  | mixed => H^1385
  | mixedL => H^1278*V^581
  | mixedR => H^1163*W^562
  | mixedQ => H^1328*V^671*W^826
  | mixedSmall => H^1195*V^487*W^568

def footprint (r : Row) (H V W : ℝ) : ℝ := match r with
  | shear | terminal => H*H
  | shearQ => H*H*W
  | terminalQ | mixedQ => H*V*W
  | mixed => H
  | mixedL => H*V
  | mixedR | mixedSmall => H*W

theorem factor_scale (r : Row) {H V W : ℝ} (h : 0 < H) (v : 0 < V) (w : 0 < W) :
    r.cert.factor (r.sx H V W) (r.sy H W) (r.sz H W) = r.gain H V W := by
  cases r <;> simp only [gain,cert,sx,sy,sz,Cert.factor,Cert.rx,Cert.ry,Cert.rz] <;>
    rw [div_eq_iff (by positivity)] <;> ring

theorem gain_exact (r : Row) (H V W : ℝ) :
    (r.footprint H V W ^ 3)^(r.cert.m - 1) * (H^r.n * V^r.a * W^r.b) = r.gain H V W * W^r.extra := by
  cases r <;> norm_num [footprint,gain,n,a,b,extra,cert,Cert.m] <;> ring

theorem scale_pos (r : Row) {H V W : ℝ} (h : 0 < H) (v : 0 < V) (w : 0 < W) :
    0 < r.sx H V W ∧ 0 < r.sy H W ∧ 0 < r.sz H W ∧ 0 < r.footprint H V W := by
  cases r <;> simp only [sx,sy,sz,footprint] <;> exact ⟨by positivity,by positivity,by positivity,by positivity⟩

theorem small_det (H u w : ℝ) : mixedSmall.gain H (u*w) w = H^1195 * u^487 * w^1055 := by
  simp only [gain]
  ring

#print axioms factor_scale
#print axioms gain_exact
#print axioms scale_pos
#print axioms small_det
end PaperII.LVChart.Row

/-! II1592–1632. Net widths at the original anchor. U and W are clamped
to one even when u is small. Only the determinant uses the product band. -/
namespace PaperII.LVChart.Row

def band (r : Row) (u w : ℝ) : ℝ := match r with
  | mixedSmall => u*w | _ => max 1 u

def regime (r : Row) (C H u w : ℝ) : Prop := match r with
  | shear => max 1 u ≤ C*H ∧ max 1 w ≤ C
  | shearQ => max 1 u ≤ C*H
  | terminal => max 1 u ≤ C ∧ max 1 w ≤ C*H
  | terminalQ => H ≤ C*max 1 w
  | mixed => max 1 u ≤ C ∧ max 1 w ≤ C
  | mixedL => max 1 w ≤ C
  | mixedR => 1 ≤ w ∧ u*w ≤ C
  | mixedQ => 1 ≤ u ∧ 1 ≤ w
  | mixedSmall => u < 1 ∧ 1 ≤ w ∧ 1 ≤ u*w

variable {C H u w : ℝ}

theorem band_one (r : Row) (hr : r.regime C H u w) : 1 ≤ r.band u w := by
  cases r <;> simp only [regime,band] at * <;> first | exact le_max_left _ _ | exact hr.2.2

theorem width_product (H U W : ℝ) :
    U*(H*U)*(H*U*W)*(H*W)*W = H^3 * U^3 * W^3 := by ring

theorem footprint_bound (r : Row) (hc : 1 ≤ C) (h : 0 < H) (hr : r.regime C H u w) :
    H * max 1 u * max 1 w ≤ C^2 * r.footprint H (r.band u w) (max 1 w) := by
  have hu : 0 < max 1 u := zero_lt_one.trans_le (le_max_left _ _)
  have hw : 0 < max 1 w := zero_lt_one.trans_le (le_max_left _ _)
  have hc' : 0 < C := zero_lt_one.trans_le hc
  have hc2 : C ≤ C^2 := by simpa only [pow_one] using pow_le_pow_right₀ hc (by decide : 1 ≤ 2)
  have h2 := hc.trans hc2
  cases r <;> simp only [regime,footprint,band] at hr ⊢
  · calc
      _ ≤ H*(C*H)*C := by gcongr; exact hr.1; exact hr.2
      _ = _ := by ring
  · calc
      _ ≤ H*(C^2*H)*max 1 w := by gcongr; exact hr.trans (by gcongr)
      _ = _ := by ring
  · calc
      _ ≤ H*C*(C*H) := by gcongr; exact hr.1; exact hr.2
      _ = _ := by ring
  · exact le_mul_of_one_le_left (by positivity) h2
  · calc
      _ ≤ H*C*C := by gcongr; exact hr.1; exact hr.2
      _ = _ := by ring
  · calc
      _ ≤ H*max 1 u*C^2 := by gcongr; exact hr.trans hc2
      _ = _ := by ring
  · have hu' : max 1 u ≤ C^2 := by
      apply le_trans _ hc2
      apply max_le hc
      rcases le_total u 0 with h0|h0
      · exact h0.trans hc'.le
      exact (le_mul_of_one_le_right h0 hr.1).trans hr.2
    calc
      _ ≤ H*C^2*max 1 w := by gcongr
      _ = _ := by ring
  · exact le_mul_of_one_le_left (by positivity) h2
  · rw [max_eq_left hr.1.le,mul_one]
    exact le_mul_of_one_le_left (by positivity) h2

theorem net_bound (r : Row) (hc : 1 ≤ C) (h : 0 < H) (hr : r.regime C H u w)
    {N : ℝ} (hn : N ≤ C*(H^3*(max 1 u)^3*(max 1 w)^3)) :
    N ≤ C^7 * r.footprint H (r.band u w) (max 1 w)^3 := by
  have hC : 0 < C := zero_lt_one.trans_le hc
  have hu : 0 < max 1 u := zero_lt_one.trans_le (le_max_left _ _)
  have hw : 0 < max 1 w := zero_lt_one.trans_le (le_max_left _ _)
  have he := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (r.footprint_bound hc h hr) 3) hC.le
  rw [mul_pow,mul_pow,mul_pow] at he
  exact hn.trans (he.trans_eq (by ring))

#print axioms band_one
#print axioms width_product
#print axioms footprint_bound
#print axioms net_bound
end PaperII.LVChart.Row

/-! II1592–1632. The power of the net is determined by the
certificate. All suppressed constants here may be taken to be powers
of the same P before choosing H and the displacement bands. -/
namespace PaperII.LVChart.Row

private theorem pay {C H V W X Δ N : ℝ} (r : Row) (hc : 1 ≤ C)
    (h : 0 < H) (v : 0 < V) (w : 0 < W)
    (_hX : 0 ≤ X) (hx : X ≤ C) (hn : 0 ≤ N)
    (hnet : N ≤ C^7 * r.footprint H V W ^ 3)
    (hΔ : 0 < Δ) (hl : r.gain H V W ≤ C*Δ) :
    X * Δ⁻¹ * N^(r.cert.m - 1) ≤ C^30 * r.weight H V W := by
  have hC : 0 < C := zero_lt_one.trans_le hc
  have hp := (r.scale_pos h v w).2.2.2
  have hm : 1 + 7*(r.cert.m - 1) + 1 ≤ 30 := by
    have := Cert.arities r.cert
    omega
  rw [weight,← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ ≤ C * Δ⁻¹ * (C^7 * r.footprint H V W ^ 3)^(r.cert.m - 1) *
        (H^r.n * V^r.a * W^r.b) := by gcongr
    _ = C^(1 + 7*(r.cert.m - 1)) * Δ⁻¹ * (r.gain H V W * W^r.extra) := by
      rw [mul_pow,pow_add,pow_one,pow_mul,← gain_exact]
      ring
    _ ≤ C^(1 + 7*(r.cert.m - 1)) * Δ⁻¹ * ((C*Δ)*W^r.extra) := by gcongr
    _ = C^(1 + 7*(r.cert.m - 1) + 1) * W^r.extra := by
      rw [pow_succ C (1 + 7*(r.cert.m - 1))]
      field_simp
      ring
    _ ≤ C^30 * W^r.extra := by exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc hm) (by positivity)

theorem frame_cost (r : Row) {C H u w X Δ N : ℝ}
    (hc : 1 ≤ C) (h : 0 < H) (hh : r.regime C H u w)
    (hX : 0 ≤ X) (hx : X ≤ C) (hn : 0 ≤ N)
    (hnet : N ≤ C*(H^3*(max 1 u)^3*(max 1 w)^3))
    (hΔ : 0 < Δ) (hl : r.gain H (r.band u w) (max 1 w) ≤ C*Δ) :
    X * Δ⁻¹ * N^(r.cert.m - 1) ≤ C^30 * r.weight H (r.band u w) (max 1 w) := by
  exact pay r hc h (zero_lt_one.trans_le (r.band_one hh))
    (zero_lt_one.trans_le (le_max_left _ _)) hX hx hn (r.net_bound hc h hh hnet) hΔ hl

theorem terminal_bound {C H u w : ℝ}
    (hc : 1 ≤ C) (h : 0 < H) (hr : terminalQ.regime C H u w) :
    terminalQ.weight H (terminalQ.band u w) (max 1 w) ≤ C^943 / (H^1932 * (max 1 u)^560) := by
  have hC : 0 < C := zero_lt_one.trans_le hc
  have hu : 0 < max 1 u := zero_lt_one.trans_le (le_max_left _ _)
  have hw : 0 < max 1 w := zero_lt_one.trans_le (le_max_left _ _)
  simp only [weight,n,a,b,extra,band,pow_zero]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have he : H^943 ≤ (C * max 1 w)^943 := pow_le_pow_left₀ h.le hr 943
  calc
    _ = (H^989 * max 1 u ^ 560) * H^943 := by ring
    _ ≤ (H^989 * max 1 u ^ 560) * (C * max 1 w)^943 := by gcongr
    _ = _ := by ring

#print axioms frame_cost
#print axioms terminal_bound
#print axioms pay
end PaperII.LVChart.Row
