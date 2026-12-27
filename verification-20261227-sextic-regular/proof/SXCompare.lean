import SXGain

/-! II1307–1405. The three diagonal coordinates may change
sign independently. Uniform two-sided comparison by B costs at most
B^700 in any of the nine absolute determinants. We keep the powers in
the numerator and denominator separate for this coarse estimate. -/
noncomputable section
namespace PaperII.SRChart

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
    (ha : a ≤ B^378*c) (hd : d ≤ B^n*b) (hb : 0 < b) (hc : 0 ≤ c) (hd' : 0 < d)
    (hB : 1 ≤ B) (hn : n ≤ 322) : a/b ≤ B^700*(c/d) := by
  rw [← mul_div_assoc,div_le_div_iff₀ hb hd']
  have hp := zero_lt_one.trans_le hB
  calc
    _ ≤ (B^378*c)*(B^n*b) := mul_le_mul ha hd hd'.le (by positivity)
    _ = B^(378+n)*c*b := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hB (by omega)) hc) hb.le

variable {x y z X Y Z B H U V W : ℝ}

theorem compare_factor (c : Model) (hB : 1 ≤ B) (hX : 0 < X) (hY : 0 < Y)
    (hZ : 0 < Z) (hx : AxisBounds B X x) (hy : AxisBounds B Y y) (hz : AxisBounds B Z z) :
    c.factor X Y Z ≤ B^700*|c.factor x y z| := by
  have ax := abs_pos.mpr (hx.ne_zero hX)
  have ay := abs_pos.mpr (hy.ne_zero hY)
  have az := abs_pos.mpr (hz.ne_zero hZ)
  unfold Model.factor
  simp only [abs_div,abs_mul,abs_pow]
  refine ratio_loss (prod3 hX.le hY.le hZ.le hx.1 hy.1 hz.1 126 126 126)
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
    {Δ : ℝ} (hΔ : Δ*2^150*B^700 ≤ c.gain H U V W) :
    x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ Δ*2^150 ≤ |c.factor x y z| := by
  obtain ⟨hX,hY,hZ⟩ := axes_pos c hH hU hV hW
  refine ⟨hx.ne_zero hX,hy.ne_zero hY,hz.ne_zero hZ,?_⟩
  apply le_of_mul_le_mul_left _ (pow_pos (zero_lt_one.trans_le hB) 700)
  rw [mul_comm (B^700)]
  rw [← gain_factor c hH hU hV hW] at hΔ
  exact hΔ.trans (compare_factor c hB hX hY hZ hx hy hz)

#print axioms AxisBounds.ne_zero
#print axioms prod3
#print axioms ratio_loss
#print axioms compare_factor
#print axioms axes_pos
#print axioms signed_threshold
end PaperII.SRChart
