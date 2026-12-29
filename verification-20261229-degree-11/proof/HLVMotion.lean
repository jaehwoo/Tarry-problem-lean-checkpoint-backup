import HLVChartCost
import SharpNetD
import DOriginalBox
import PaperILean.OriginalUpperBodyFlow

section
/-! I1522–1561 and II1592–1632. Changes by the conditioned factors in
the comparison scales can be absorbed uniformly, including negative
effective exponents. The overlap alternatives include zero rates. -/
noncomputable section
namespace PaperII.LVChart

structure Close (D x y : ℝ) : Prop where
  pos : 0 < y
  lo : x ≤ D*y
  hi : y ≤ D*x

private theorem triple {x y z x' y' z' D : ℝ} (i j k : ℕ)
    (_hd : 1 ≤ D) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h1 : x ≤ D*x') (h2 : y ≤ D*y') (h3 : z ≤ D*z') :
    x^i * y^j * z^k ≤ D^(i+j+k) * (x'^i * y'^j * z'^k) := by
  have h := mul_le_mul (mul_le_mul (pow_le_pow_left₀ hx.le h1 i)
    (pow_le_pow_left₀ hy.le h2 j) (by positivity) (pow_nonneg (hx.le.trans h1) _))
    (pow_le_pow_left₀ hz.le h3 k) (by positivity)
    (mul_nonneg (pow_nonneg (hx.le.trans h1) _) (pow_nonneg (hy.le.trans h2) _))
  apply h.trans_eq
  simp only [pow_add,mul_pow]
  ring

theorem Cert.conditioned (c : Cert) {x y z x' y' z' D : ℝ}
    (hd : 1 ≤ D) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h1 : Close D x x') (h2 : Close D y y') (h3 : Close D z z') :
    c.factor x y z ≤ D^6006 * c.factor x' y' z' := by
  have hx' := h1.pos
  have hy' := h2.pos
  have hz' := h3.pos
  have hd0 : 0 < D := zero_lt_one.trans_le hd
  have htop := triple 1001 1001 1001 hd hx hy hz h1.lo h2.lo h3.lo
  have hbot := triple c.rx c.ry c.rz hd hx' hy' hz' h1.hi h2.hi h3.hi
  have hs : 1001+1001+1001 + (c.rx+c.ry+c.rz) ≤ 6006 := by cases c <;> decide
  rw [factor, factor, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul htop hbot (by positivity) (by positivity)).trans ?_
  have hp := pow_le_pow_right₀ hd hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ x'^1001*y'^1001*z'^1001))
    (by positivity : 0 ≤ x^c.rx*y^c.ry*z^c.rz))
  simp only [pow_add]
  exact le_of_eq (by ring)

namespace Row
theorem gain_conditioned (r : Row) {D H V W x y z Δ : ℝ}
    (hd : 1 ≤ D) (h : 0 < H) (v : 0 < V) (w : 0 < W)
    (h1 : Close D (r.sx H V W) x) (h2 : Close D (r.sy H W) y)
    (h3 : Close D (r.sz H W) z)
    (hdet : r.cert.factor x y z ≤ D * Δ) :
    r.gain H V W ≤ D^6007 * Δ := by
  obtain ⟨hx,hy,hz,_⟩ := r.scale_pos h v w
  rw [← r.factor_scale h v w]
  have hD := zero_le_one.trans hd
  refine (r.cert.conditioned hd hx hy hz h1 h2 h3).trans
    ((mul_le_mul_of_nonneg_left hdet (by positivity)).trans_eq ?_)
  rw [pow_succ D 6006, mul_assoc]

theorem mixed_exhaustion {u w H C U W T : ℝ} (hc : 1 ≤ C)
    (hU : U ≤ C) (hw : 1 ≤ W) (hW : W ≤ C) (ht : 1 ≤ T) (hT : T ≤ C) :
    (u ≤ U ∧ w ≤ W ∧ mixed.regime C H u w) ∨
    (U < u ∧ w ≤ W ∧ mixedL.regime C H u w) ∨
    (W < w ∧ u*w ≤ T ∧ mixedR.regime C H u w) ∨
    (W < w ∧ T < u*w ∧ (mixedQ.regime C H u w ∨ mixedSmall.regime C H u w)) := by
  rcases le_or_gt w W with h|h
  · have he := max_le hc (h.trans hW)
    rcases le_or_gt u U with l|l
    · exact .inl ⟨l,h,max_le hc (l.trans hU),he⟩
    · exact .inr (.inl ⟨l,h,he⟩)
  · have hw' := hw.trans h.le
    refine .inr (.inr ?_)
    rcases le_or_gt (u*w) T with l|l
    · exact .inl ⟨h,l,hw',l.trans hT⟩
    · refine .inr ⟨h,l,?_⟩
      rcases le_or_gt 1 u with hu|hu
      · exact .inl ⟨hu,hw'⟩
      · exact .inr ⟨hu,hw',ht.trans l.le⟩

#print axioms gain_conditioned
#print axioms mixed_exhaustion
#print axioms triple
end Row
#print axioms Cert.conditioned
end PaperII.LVChart

namespace PaperII.LVChart.Row

theorem first_shear_split {H u w C W : ℝ} (hc : 1 ≤ C) (hW : W ≤ C) (hu : max 1 u ≤ C*H) :
    (w ≤ W ∧ shear.regime C H u w) ∨ (W < w ∧ shearQ.regime C H u w) := by
  rcases le_or_gt w W with h|h
  · exact .inl ⟨h,hu,max_le hc (h.trans hW)⟩
  · exact .inr ⟨h,hu⟩

theorem terminal_split {H u w C U : ℝ} (hc : 1 ≤ C) (hU : U ≤ C)
    (hw : max 1 w ≤ C*H) (hw' : H ≤ C*max 1 w) :
    (u ≤ U ∧ terminal.regime C H u w) ∨ (U < u ∧ terminalQ.regime C H u w) := by
  rcases le_or_gt u U with h|h
  · exact .inl ⟨h,max_le hc (h.trans hU),hw⟩
  · exact .inr ⟨h,hw'⟩

#print axioms first_shear_split
#print axioms terminal_split
end PaperII.LVChart.Row

/-! I1540–1550 and II845. Exact return from moving gauge coordinates
to the original anchored frame, including the unchanged d-level.
In particular the fifth coordinate need not be uniformly bounded. -/
open PaperI PaperI.OriginalNets PaperI.SharpNet
namespace PaperII.LVChart

def gauge (b e : ℝ) : Gp := ![-b,0,0,0,0,e]
def anchored (b₀ e₀ b e : ℝ) (x : Gp) : Gp :=
  originalUpperAffineComp (originalUpperAffineComp (gauge (-b₀) (-e₀)) x) (gauge b e)

theorem anchored_eq (b₀ e₀ b e : ℝ) (x : Gp) :
    anchored b₀ e₀ b e x =
      ![x 0 + b₀ - b, x 1 + b₀*x 3, x 2 + b₀*x 4 + (x 1 + b₀*x 3)*e,
        x 3, x 4 + x 3*e, x 5 + e - e₀] := by
  ext i
  fin_cases i <;> simp [anchored,gauge,originalUpperAffineComp] <;> ring

theorem anchored_level (b₀ e₀ b e : ℝ) (x : Gp) : anchored b₀ e₀ b e x 3 = x 3 := by
  exact congrFun (anchored_eq b₀ e₀ b e x) 3

def rawWidths (H u w : ℝ) : Gp := ![u,H*u,H*(1+u*w),H,H*w,w]

private theorem bound3 {x b c C V : ℝ} (hc : 1 ≤ C) (hv : 1 ≤ V)
    (hx : |x| ≤ C*V) (hb : |b| ≤ C) (h : |c| ≤ C) : |x + b - c| ≤ 5*C^3*V := by
  have hc0 := zero_le_one.trans hc
  have hv0 := zero_le_one.trans hv
  have h1 : C ≤ C*V := le_mul_of_one_le_right hc0 hv
  have h2 : C*V ≤ C^3*V :=
    mul_le_mul_of_nonneg_right (by simpa only [pow_one] using pow_le_pow_right₀ hc (by decide : 1 ≤ 3)) hv0
  have ht := abs_add_le (x+b) (-c)
  rw [abs_neg, ← sub_eq_add_neg] at ht
  linarith only [ht,abs_add_le x b,hx,hb,h,h1,h2,mul_nonneg hc0 hv0]

private theorem bound2 {x b y C V : ℝ} (hc : 1 ≤ C) (hv : 0 ≤ V)
    (hx : |x| ≤ C*V) (hb : |b| ≤ C) (hy : |y| ≤ C*V) :
    |x + b*y| ≤ 2*C^2*V := by
  have hc0 := zero_le_one.trans hc
  have h1 : C*V ≤ C^2*V :=
    mul_le_mul_of_nonneg_right (by simpa only [pow_one] using pow_le_pow_right₀ hc (by decide : 1 ≤ 2)) hv
  have h2 : |b*y| ≤ C*(C*V) := by rw [abs_mul]; gcongr
  linarith only [h1,h2,abs_add_le x (b*y),hx]

theorem anchored_fits {C H u w b₀ e₀ b e : ℝ} {x : Gp}
    (hc : 1 ≤ C) (hH : 1 ≤ H) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hb₀ : |b₀| ≤ C) (he₀ : |e₀| ≤ C) (hb : |b| ≤ C) (he : |e| ≤ C)
    (hr : Fits C (rawWidths H u w) x) :
    Fits (5*C^3) (DBox H (max 1 u) (max 1 w)) (anchored b₀ e₀ b e x) := by
  let U := max 1 u
  let W := max 1 w
  have hu1 : 1 ≤ U := le_max_left _ _
  have hw1 : 1 ≤ W := le_max_left _ _
  have hu' : u ≤ U := le_max_right _ _
  have hw' : w ≤ W := le_max_right _ _
  have hU := zero_le_one.trans hu1
  have hW := zero_le_one.trans hw1
  have h := zero_le_one.trans hH
  have hc0 := zero_le_one.trans hc
  have h01 : C ≤ C^2 := by simpa only [pow_one] using pow_le_pow_right₀ hc (by decide : 1 ≤ 2)
  have h02 : C^2 ≤ C^3 := pow_le_pow_right₀ hc (by decide)
  have h03 : 2*C^2 ≤ 5*C^3 := by linarith
  have h0 : |x 0| ≤ C*u := hr 0
  have h1 : |x 1| ≤ C*(H*u) := hr 1
  have h2 : |x 2| ≤ C*(H*(1+u*w)) := hr 2
  have h3 : |x 3| ≤ C*H := hr 3
  have h4 : |x 4| ≤ C*(H*w) := hr 4
  have h5 : |x 5| ≤ C*w := hr 5
  have huH := le_mul_of_one_le_right h hu1
  have hwH := le_mul_of_one_le_right h hw1
  have hz : |x 1 + b₀*x 3| ≤ 2*C^2*(H*U) :=
    bound2 hc (by positivity) (h1.trans (by gcongr)) hb₀ (h3.trans (by gcongr))
  rw [anchored_eq]
  intro i
  fin_cases i
  · exact bound3 hc hu1 (h0.trans (mul_le_mul_of_nonneg_left hu' hc0)) hb₀ hb
  · exact hz.trans (mul_le_mul_of_nonneg_right h03 (by positivity))
  · change |x 2 + b₀*x 4 + (x 1 + b₀*x 3)*e| ≤ 5*C^3*(H*U*W)
    have huW := le_mul_of_one_le_right (mul_nonneg h hU) hw1
    have hv : 1 + u*w ≤ 2*(U*W) := by
      have h1w := hu1.trans (le_mul_of_one_le_right hU hw1)
      have huw : u*w ≤ U*W := by gcongr
      linarith only [h1w,huw]
    have hx : |x 2| ≤ C^3*(H*(2*(U*W))) := h2.trans (by gcongr; exact h01.trans h02)
    have h4' : H*w ≤ H*U*W := mul_le_mul huH hw' hw (by positivity)
    have hy : |b₀*x 4| ≤ C^3*(H*U*W) := by
      rw [abs_mul]
      calc
        _ ≤ C*(C*(H*U*W)) := by gcongr; exact h4.trans (by gcongr)
        _ = C^2*(H*U*W) := by ring
        _ ≤ _ := by gcongr
    have hz' : |(x 1 + b₀*x 3)*e| ≤ 2*C^2*(H*U*W)*C := by
      rw [abs_mul]
      exact mul_le_mul (hz.trans (by gcongr)) he (abs_nonneg _) (by positivity)
    linarith only [hx,hy,hz',abs_add_le (x 2) (b₀*x 4),
      abs_add_le (x 2 + b₀*x 4) ((x 1 + b₀*x 3)*e)]
  · exact h3.trans (mul_le_mul_of_nonneg_right (by linarith : C ≤ 5*C^3) h)
  · change |x 4 + x 3*e| ≤ 5*C^3*(H*W)
    rw [mul_comm (x 3) e]
    exact (bound2 hc (by positivity : 0 ≤ H*W) (h4.trans (by gcongr)) he
      (h3.trans (by gcongr))).trans (by gcongr)
  · exact bound3 hc hw1 (h5.trans (mul_le_mul_of_nonneg_left hw' hc0)) he he₀

#print axioms anchored_eq
#print axioms anchored_level
#print axioms anchored_fits
#print axioms bound2
#print axioms bound3
end PaperII.LVChart
end
end

section
/-! II1592–1632. The path bound in the original d-box is degree independent.
The time interval ends at 4 because the longest certificate uses five nodes. -/
namespace PaperII.LVChart
export PaperII.DChart (path_box path_box_pow)
end PaperII.LVChart
end

section
/-! I1535–1548 and II1592–1632. Right multiplication by the inverse moving
gauge, followed by the fixed change of initial frame, on an arbitrary
parameter domain. The derivative uses the original body velocity. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.LVChart

def moving (x : Gp) (b e : ℝ) : Gp := originalUpperAffineComp x (gauge (-b) (-e))

def moved (x : ℝ → Gp) (b e : ℝ → ℝ) (t : ℝ) : Gp :=
  originalUpperRelativeFrame (moving (x 0) (b 0) (e 0)) (moving (x t) (b t) (e t))

def movedRate (v : Gp) (b e db de : ℝ) : Gp :=
  ![v 0 + db,v 1 - b*v 3,v 2 - b*v 4 - e*(v 1 - b*v 3),v 3,v 4 - e*v 3,v 5 - de]

theorem moving_eq (x : Gp) (b e : ℝ) :
    moving x b e = ![x 0+b,x 1,x 2-x 1*e,x 3,x 4-x 3*e,x 5-e] := by
  ext i
  fin_cases i <;> simp [moving,gauge,originalUpperAffineComp] <;> ring

theorem moved_zero (x : ℝ → Gp) (b e : ℝ → ℝ) : moved x b e 0 = 0 :=
  originalUpperRelativeFrame_self _

theorem moved_comp (x : ℝ → Gp) (b e : ℝ → ℝ) (t : ℝ) :
    originalUpperAffineComp
      (originalUpperAffineComp (moving (x 0) (b 0) (e 0)) (moved x b e t))
      (gauge (b t) (e t)) = x t := by
  rw [moved,relative_comp,moving_eq]
  ext i
  fin_cases i <;> simp [gauge,originalUpperAffineComp]

theorem moved_d (x : ℝ → Gp) (b e : ℝ → ℝ) (t : ℝ) :
    moved x b e t 3 = x t 3 - x 0 3 := by
  have h := congrFun (moved_comp x b e t) 3
  rw [moving_eq] at h
  change x 0 3 + moved x b e t 3 + 0 = x t 3 at h
  linarith only [h]

theorem left_deriv (l : Gp) {x : ℝ → Gp} {v : Gp} {t : ℝ} {I : Set ℝ}
    (hx : HasDerivWithinAt x (originalUpperBodyVelocity (x t) v) I t) :
    HasDerivWithinAt (fun s => originalUpperAffineComp l (x s))
      (originalUpperBodyVelocity (originalUpperAffineComp l (x t)) v) I t := by
  have h := hasDerivWithinAt_pi.mp hx
  apply hasDerivWithinAt_pi.mpr
  intro i
  fin_cases i
  · exact (h 0).const_add (l 0)
  · change HasDerivWithinAt (fun s => l 1 + x s 1 + l 0 * x s 3)
      (v 1 + (l 0 + x t 0) * v 3) I t
    convert ((h 1).const_add (l 1)).add ((h 3).const_mul (l 0)) using 1
    change v 1 + (l 0 + x t 0) * v 3 = v 1 + x t 0 * v 3 + l 0 * v 3
    ring
  · change HasDerivWithinAt (fun s => l 2 + x s 2 + l 0 * x s 4 + l 1 * x s 5)
      (v 2 + (l 0 + x t 0) * v 4 + (l 1 + x t 1 + l 0 * x t 3) * v 5) I t
    convert (((h 2).const_add (l 2)).add ((h 4).const_mul (l 0))).add
      ((h 5).const_mul (l 1)) using 1
    change v 2 + (l 0 + x t 0) * v 4 + (l 1 + x t 1 + l 0 * x t 3) * v 5 =
      v 2 + x t 0 * v 4 + x t 1 * v 5 + l 0 * (v 4 + x t 3 * v 5) + l 1 * v 5
    ring
  · exact (h 3).const_add (l 3)
  · change HasDerivWithinAt (fun s => l 4 + x s 4 + l 3 * x s 5)
      (v 4 + (l 3 + x t 3) * v 5) I t
    convert ((h 4).const_add (l 4)).add ((h 5).const_mul (l 3)) using 1
    change v 4 + (l 3 + x t 3) * v 5 = v 4 + x t 3 * v 5 + l 3 * v 5
    ring
  · exact (h 5).const_add (l 5)

theorem moving_deriv {x : ℝ → Gp} {b e : ℝ → ℝ} {v : Gp} {db de t : ℝ} {I : Set ℝ}
    (hx : HasDerivWithinAt x (originalUpperBodyVelocity (x t) v) I t)
    (hb : HasDerivWithinAt b db I t) (he : HasDerivWithinAt e de I t) :
    HasDerivWithinAt (fun s => moving (x s) (b s) (e s))
      (originalUpperBodyVelocity (moving (x t) (b t) (e t))
        (movedRate v (b t) (e t) db de)) I t := by
  have h := hasDerivWithinAt_pi.mp hx
  simp only [moving_eq]
  apply hasDerivWithinAt_pi.mpr
  intro i
  fin_cases i
  · exact (h 0).add hb
  · change HasDerivWithinAt (fun s => x s 1)
      (v 1 - b t * v 3 + (x t 0 + b t) * v 3) I t
    rw [show v 1 - b t * v 3 + (x t 0 + b t) * v 3 = v 1 + x t 0 * v 3 by ring]
    exact h 1
  · change HasDerivWithinAt (fun s => x s 2 - x s 1 * e s)
      (v 2 - b t*v 4 - e t*(v 1 - b t*v 3) + (x t 0 + b t)*(v 4 - e t*v 3) +
        x t 1*(v 5-de)) I t
    convert (h 2).sub ((h 1).mul he) using 1
    change v 2 - b t*v 4 - e t*(v 1 - b t*v 3) + (x t 0 + b t)*(v 4 - e t*v 3) +
        x t 1*(v 5-de) =
      v 2 + x t 0*v 4 + x t 1*v 5 - ((v 1 + x t 0*v 3)*e t + x t 1*de)
    ring
  · exact h 3
  · change HasDerivWithinAt (fun s => x s 4 - x s 3 * e s)
      (v 4 - e t*v 3 + x t 3*(v 5-de)) I t
    convert (h 4).sub ((h 3).mul he) using 1
    change v 4 - e t*v 3 + x t 3*(v 5-de) = v 4 + x t 3*v 5 - (v 3*e t + x t 3*de)
    ring
  · exact (h 5).sub he

theorem moved_deriv {x : ℝ → Gp} {b e : ℝ → ℝ} {v : Gp} {db de t : ℝ} {I : Set ℝ}
    (hx : HasDerivWithinAt x (originalUpperBodyVelocity (x t) v) I t)
    (hb : HasDerivWithinAt b db I t) (he : HasDerivWithinAt e de I t) :
    HasDerivWithinAt (moved x b e)
      (originalUpperBodyVelocity (moved x b e t) (movedRate v (b t) (e t) db de)) I t :=
  left_deriv (originalUpperAffineInv (moving (x 0) (b 0) (e 0))) (moving_deriv hx hb he)

theorem mixed_rates {v : Gp} (h : v 3 = 1) (db de : ℝ) :
    movedRate v (v 1) (v 4) db de =
      ![v 0 + db,0,v 2 - v 1*v 4,1,0,v 5 - de] := by
  rw [movedRate,h]
  simp

#print axioms moving_eq
#print axioms moved_zero
#print axioms moved_comp
#print axioms moved_d
#print axioms left_deriv
#print axioms moving_deriv
#print axioms moved_deriv
#print axioms mixed_rates
end PaperII.LVChart
end

/-! I1539 and II1592–1632. The signed sampling increment multiplies
the body velocity and both derivatives of the moving gauge.
The gauge values themselves stay unchanged. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.LVChart

theorem movedRate_zero_gauge (v : Gp) : movedRate v 0 0 0 0 = v := by
  ext i
  fin_cases i <;> simp [movedRate]

theorem movedRate_smul (v : Gp) (b e db de d : ℝ) :
    movedRate (d • v) b e (d*db) (d*de) = d • movedRate v b e db de := by
  ext i
  fin_cases i <;> simp [movedRate] <;> ring

theorem mixed_rates_spaced {v : Gp} (h : v 3 = 1) (d db de : ℝ) :
    movedRate (d • v) (v 1) (v 4) (d*db) (d*de) =
      ![d*(v 0+db),0,d*(v 2-v 1*v 4),d,0,d*(v 5-de)] := by
  rw [movedRate_smul,mixed_rates h]
  ext i
  fin_cases i <;> simp

#print axioms movedRate_zero_gauge
#print axioms movedRate_smul
#print axioms mixed_rates_spaced
end PaperII.LVChart
end
end
