import HLRScale

/-! Characters on the ten prescribed diagonals at II1592–1633.
For Cd the parameter U is the exact starred displacement, while
for Me the parameter W is the maximum of the two endpoint widths. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.LRChart
open PaperII.LVChart (diagonalState)
def Model.first : Model → ℝ → ℝ → ℝ → ℝ
  | .Mf,H,_,_ => H
  | .Pf,H,_,W => H*W
  | .Cf,_,U,W => W*U
  | .Pa,H,_,_ => H^2
  | .Cb,H,U,W | .Ce,H,U,W => H*U*W
  | .Me,H,_,W => H*W
  | .Le,H,U,_ => U*H
  | .Md,H,_,_ => H
  | .Cd,H,U,W => H*U*W

def Model.middle : Model → ℝ → ℝ → ℝ → ℝ
  | .Mf,_,_,_ => 1
  | .Pf,_,U,_ | .Cf,_,U,_ => U
  | .Pa,H,_,_ => H
  | .Cb,_,U,W | .Ce,_,U,W => U*W
  | .Me,H,_,_ => H
  | .Le,H,_,_ => H
  | .Md,H,_,W => H*W
  | .Cd,H,_,W => H*W

def Model.third : Model → ℝ → ℝ → ℝ → ℝ
  | .Mf,H,_,_ | .Pf,H,_,_ | .Cf,H,_,_ => H
  | .Le,H,V,_ => H/V
  | _,_,_,W => W

def Model.gain : Model → ℝ → ℝ → ℝ → ℝ → ℝ
  | .Mf,H,_,_,_ => H^1305
  | .Pf,H,_,_,W => H^1145*W^581
  | .Cf,H,U,_,W => H^234*U^1003*W^585
  | .Pa,H,_,_,_ => H^1726
  | .Ce,H,U,_,W => H^744*U^1017*W^750
  | .Cb,H,U,_,W => H^640*U^1160*W^639
  | .Me,H,_,_,_ => H^1305
  | .Le,H,U,V,_ => H^1145*U^581*V^3
  | .Md,H,_,_,W => H^1163*W^562
  | .Cd,H,U,_,W => H^1265*U^577*W^981

def Model.diag (c : Model) (H U V W : ℝ) : Fin 3 → ℝ :=
  ![c.first H U W,c.middle H U W,c.third H V W]

theorem gain_factor (c : Model) {H U V W : ℝ} (hH : 0 < H) (hU : 0 < U)
    (hV : 0 < V) (hW : 0 < W) :
    c.factor (c.first H U W) (c.middle H U W) (c.third H V W) = c.gain H U V W := by
  cases c <;> simp only [Model.factor,Model.first,Model.middle,Model.third,Model.gain,exponents,
    show (2:Fin 3) = Fin.succ (Fin.succ 0) by decide,
    show (1:Fin 3) = Fin.succ 0 by decide, Matrix.cons_val_succ, Matrix.cons_val_zero] <;>
    rw [div_eq_iff (by positivity)] <;> (try field_simp) <;> ring

attribute [local irreducible] volume Model.gain Model.factor
theorem dilated_det (c : Model) {H U V W : ℝ} (hH : 0 < H) (hU : 0 < U)
    (hV : 0 < V) (hW : 0 < W) (h : Fin c.m → Gp) :
    volume c (fun t => diagonalState (c.diag H U V W) (h t)) =
      c.gain H U V W * volume c h := by
  have hx : c.first H U W ≠ 0 := by cases c <;> simp only [Model.first] <;> positivity
  have hy : c.middle H U W ≠ 0 := by cases c <;> simp only [Model.middle] <;> positivity
  have hz : c.third H V W ≠ 0 := by cases c <;> simp only [Model.third] <;> positivity
  unfold Model.diag
  rw [volume_diag c hx hy hz h,gain_factor c hH hU hV hW]

#print axioms gain_factor
#print axioms dilated_det
end PaperII.LRChart
end

/-! II1592–1633. The three diagonal coordinates may change
sign independently. Uniform two-sided comparison by B costs at most
B^7000 in any of the ten absolute determinants. We keep the powers in
the numerator and denominator separate for this coarse estimate. -/
noncomputable section
namespace PaperII.LRChart

def AxisBounds (B X x : ℝ) := X ≤ B*|x| ∧ |x| ≤ B*X

theorem AxisBounds.ne_zero {B X x : ℝ} (h : AxisBounds B X x) (hp : 0 < X) : x ≠ 0 := by
  intro he
  have hl := hp.trans_le h.1
  rw [he,abs_zero,mul_zero] at hl
  exact lt_irrefl _ hl

private theorem prod3 {B a b c x y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ha' : a ≤ B*x) (hb' : b ≤ B*y) (hc' : c ≤ B*z) (i j k : ℕ) :
    a^i*b^j*c^k ≤ B^(i+j+k)*(x^i*y^j*z^k) := by
  calc
    _ ≤ (B*x)^i*(B*y)^j*(B*z)^k := by
      have u := ha.trans ha'
      have v := hb.trans hb'
      have w := hc.trans hc'
      gcongr
    _ = _ := by simp only [mul_pow,pow_add]; ring

private theorem ratio_loss {a b c d B : ℝ} {n : ℕ}
    (ha : a ≤ B^3003*c) (hd : d ≤ B^n*b) (hb : 0 < b) (hc : 0 ≤ c) (hd' : 0 < d)
    (hB : 1 ≤ B) (hn : n ≤ 3997) : a/b ≤ B^7000*(c/d) := by
  rw [← mul_div_assoc,div_le_div_iff₀ hb hd']
  have hp := zero_lt_one.trans_le hB
  calc
    _ ≤ (B^3003*c)*(B^n*b) := mul_le_mul ha hd hd'.le (by positivity)
    _ = B^(3003+n)*c*b := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hB (by omega)) hc) hb.le

variable {x y z X Y Z B H U V W : ℝ}

theorem compare_factor (c : Model) (hB : 1 ≤ B) (hX : 0 < X) (hY : 0 < Y)
    (hZ : 0 < Z) (hx : AxisBounds B X x) (hy : AxisBounds B Y y) (hz : AxisBounds B Z z) :
    c.factor X Y Z ≤ B^7000*|c.factor x y z| := by
  have ax := abs_pos.mpr (hx.ne_zero hX)
  have ay := abs_pos.mpr (hy.ne_zero hY)
  have az := abs_pos.mpr (hz.ne_zero hZ)
  unfold Model.factor
  simp only [abs_div,abs_mul,abs_pow]
  refine ratio_loss (prod3 hX.le hY.le hZ.le hx.1 hy.1 hz.1 1001 1001 1001)
    (prod3 ax.le ay.le az.le hx.2 hy.2 hz.2 _ _ _) (by positivity)
    (by positivity) (by positivity) hB ?_
  cases c <;> decide

theorem axes_pos (c : Model) (hH : 0 < H) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) :
    0 < c.first H U W ∧ 0 < c.middle H U W ∧ 0 < c.third H V W := by
  cases c <;> simp only [Model.first,Model.middle,Model.third] <;>
    constructor <;> first | positivity | (constructor <;> positivity)

theorem signed_threshold (c : Model) (hH : 0 < H) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hB : 1 ≤ B) (hx : AxisBounds B (c.first H U W) x)
    (hy : AxisBounds B (c.middle H U W) y) (hz : AxisBounds B (c.third H V W) z)
    {Δ : ℝ} (hΔ : Δ*2^7800*B^7000 ≤ c.gain H U V W) :
    x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ Δ*2^7800 ≤ |c.factor x y z| := by
  obtain ⟨hX,hY,hZ⟩ := axes_pos c hH hU hV hW
  refine ⟨hx.ne_zero hX,hy.ne_zero hY,hz.ne_zero hZ,?_⟩
  apply le_of_mul_le_mul_left _ (pow_pos (zero_lt_one.trans_le hB) 7000)
  rw [mul_comm (B^7000)]
  rw [← gain_factor c hH hU hV hW] at hΔ
  exact hΔ.trans (compare_factor c hB hX hY hZ hx hy hz)

#print axioms AxisBounds.ne_zero
#print axioms prod3
#print axioms ratio_loss
#print axioms compare_factor
#print axioms axes_pos
#print axioms signed_threshold
end PaperII.LRChart
end
