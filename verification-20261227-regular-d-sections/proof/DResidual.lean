import DThreshold

/-! II837–861. Check the residual coordinates at the signed reference.
The last two rows only use the product of the two displacements. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.DChart

def ResidualInput (B H : ℝ) (a : Gp) (v : Fin 3 → ℝ) (r : Row) (u w : ℝ) : Prop :=
  match r with
  | .shear => 1 ≤ B*|a 0|
  | .terminal => 1 ≤ B*|a 5|
  | .shearQ | .terminalQ =>
      Span B H (a 0) u ∧ Span B H (a 5) w ∧ B^20 ≤ u ∧ B^20 ≤ w
  | .mixed =>
      1 ≤ B*|v 2| ∧ Span B H (v 0) u ∧ Span B H (v 1) w ∧ u ≤ B^20 ∧ w ≤ B^20
  | .mixedL => True
  | .mixedR =>
      1 ≤ B*|v 2| ∧ Span B H (v 0) u ∧ Span B H (v 1) w ∧ u*w ≤ B^20
  | .mixedQ | .mixedSmall => Span B H (v 0) u ∧ Span B H (v 1) w ∧ B^20 ≤ u*w

variable {B H σ u w a b : ℝ}

private theorem abs_step (hB : 1 ≤ B) (hH : 0 ≤ H) (hs : σ*σ = 1) (n : ℕ) (x : ℝ) :
    |σ*(H/B^n)*x| = (H*|x|)/B^n := by
  have h : |σ| = 1 := by
    have he : |σ|^2 = 1 := by rw [sq_abs,pow_two,hs]
    nlinarith only [he,abs_nonneg σ]
  rw [abs_mul,abs_mul,abs_div,h,one_mul,abs_of_nonneg hH,
    abs_of_nonneg (pow_nonneg (zero_le_one.trans hB) _),div_mul_eq_mul_div]

private theorem big_simple (hB : 1 ≤ B) (hH : B^24 ≤ H) (hs : σ*σ = 1)
    (ha : 1 ≤ B*|a|) : B^2 ≤ |σ*(H/B^4)*a| := by
  have hb := zero_lt_one.trans_le hB
  rw [abs_step hB ((pow_nonneg hb.le _).trans hH) hs,le_div_iff₀ (by positivity)]
  calc
    B^2*B^4 ≤ B^2*B^4*(B*|a|) := le_mul_of_one_le_right (by positivity) ha
    _ = B^7*|a| := by ring
    _ ≤ H*|a| := mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ hB (by decide : 7 ≤ 24)).trans hH) (abs_nonneg _)

private theorem big_span (hB : 1 ≤ B) (hH : 0 ≤ H) (hs : σ*σ = 1)
    (ha : Span B H a u) (hu : B^20 ≤ u) : B^2 ≤ |σ*(H/B^4)*a| := by
  have hb := zero_lt_one.trans_le hB
  rw [abs_step hB hH hs,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hb
  calc
    B*(B^2*B^4) = B^7 := by ring
    _ ≤ B^20 := pow_le_pow_right₀ hB (by decide)
    _ ≤ _ := hu.trans ha.hi

private theorem big_product (hB : 1 ≤ B) (hH : 0 ≤ H) (hs : σ*σ = 1)
    (ha : Span B H a u) (hb : Span B H b w) (hu : B^20 ≤ u*w) :
    B^2 ≤ |σ*(H/B^4)*a| * |σ*(H/B^4)*b| := by
  have hp := zero_lt_one.trans_le hB
  rw [abs_step hB hH hs,abs_step hB hH hs,div_mul_div_comm,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < B^2 by positivity)
  calc
    B^2*(B^2*(B^4*B^4)) = B^12 := by ring
    _ ≤ B^20 := pow_le_pow_right₀ hB (by decide)
    _ ≤ u*w := hu
    _ ≤ B*(H*|a|) * (B*(H*|b|)) := mul_le_mul ha.hi hb.hi
      ((mul_nonneg hH (abs_nonneg _)).trans hb.lo) (by positivity)
    _ = B^2*(H*|a| * (H*|b|)) := by ring

private theorem small_span (hB : 1 ≤ B) (hH : 0 ≤ H) (hs : σ*σ = 1)
    (ha : Span B H a u) (hu : u ≤ B^20) : B^2 * |σ*(H/B^24)*a| ≤ 1 := by
  have hp := zero_lt_one.trans_le hB
  rw [abs_step hB hH hs,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  calc
    B^2*(H*|a|) ≤ B^2*B^20 := mul_le_mul_of_nonneg_left (ha.lo.trans hu) (by positivity)
    _ = B^22 := by ring
    _ ≤ B^24 := pow_le_pow_right₀ hB (by decide)

private theorem small_product (hB : 1 ≤ B) (hH : 0 ≤ H) (hs : σ*σ = 1)
    (ha : Span B H a u) (hb : Span B H b w) (hu : u*w ≤ B^20) :
    B^2 * (|σ*(H/B^13)*a| * |σ*(H/B^13)*b|) ≤ 1 := by
  have hp := zero_lt_one.trans_le hB
  rw [abs_step hB hH hs,abs_step hB hH hs,div_mul_div_comm,← mul_div_assoc,
    div_le_iff₀ (by positivity),one_mul]
  have h : H*|a| * (H*|b|) ≤ u*w :=
    mul_le_mul ha.lo hb.lo (by positivity) ((mul_nonneg hH (abs_nonneg _)).trans ha.lo)
  calc
    B^2*(H*|a| * (H*|b|)) ≤ B^2*B^20 :=
      mul_le_mul_of_nonneg_left (h.trans hu) (by positivity)
    _ = B^22 := by ring
    _ ≤ B^26 := pow_le_pow_right₀ hB (by decide)
    _ = B^13*B^13 := by ring

private theorem pay_big {x R : ℝ} (hB : 1 ≤ B) (hx : |x| ≤ B) (hr : B^2 ≤ R) (d : ℝ) :
    |d*x| ≤ B⁻¹ * (R*|d|) := by
  have hb := zero_lt_one.trans_le hB
  have h : B*|x| ≤ R := (mul_le_mul_of_nonneg_left hx hb.le).trans (by rwa [← pow_two])
  rw [le_inv_mul_iff₀ hb,abs_mul,mul_comm |d|,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

private theorem pay_small {x R : ℝ} (hB : 1 ≤ B) (hx : 1 ≤ B*|x|) (hr : B^2*R ≤ 1)
    (d : ℝ) : R*|d| ≤ B⁻¹ * |d*x| := by
  have hb := zero_lt_one.trans_le hB
  have h : B*R ≤ |x| := by
    apply le_of_mul_le_mul_left _ hb
    rw [← mul_assoc,← pow_two]
    exact hr.trans hx
  rw [le_inv_mul_iff₀ hb,abs_mul,mul_comm |d|,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

private theorem terminal_small {x : ℝ} (hB : 1 ≤ B) (hx : B^2*|x| ≤ 1) : |x| ≤ B⁻¹ := by
  have hb := zero_lt_one.trans_le hB
  rw [← one_div,le_div_iff₀ hb,mul_comm]
  exact (mul_le_mul_of_nonneg_right (by nlinarith only [hB] : B ≤ B^2) (abs_nonneg _)).trans hx

private theorem abs_triplet (x d y : ℝ) : |x*(d*y)| = (|x| * |y|) * |d| := by
  rw [abs_mul,abs_mul,mul_comm |d|,mul_assoc]

private theorem linear_bound {x d y : ℝ} (hB : 1 ≤ B) (hx : |x| ≤ B)
    (hy : B^2 ≤ |d*y|) : |d*x| ≤ B⁻¹*|(d*y)*d| := by
  rw [abs_mul (d*y) d]
  exact pay_big hB hx hy d

private theorem terminal_bound {x d y : ℝ} (hB : 1 ≤ B) (hx : |x| ≤ B)
    (hy : B^2 ≤ |d*y|) : |d*x| ≤ B⁻¹*|d*(d*y)| := by
  rw [mul_comm d (d*y)]
  exact linear_bound hB hx hy

private theorem original_q {x y z d a b : ℝ} (hB : 1 ≤ B)
    (hx : |x| ≤ B) (hy : |y| ≤ B) (hz : |z| ≤ B)
    (ha : B^2 ≤ |d*a|) (hb : B^2 ≤ |d*b|) :
    |d*x| ≤ B⁻¹ * |d*a*d| ∧ |d*y| ≤ B⁻¹ * |d*a*(d*(d*b))| ∧ |d*z| ≤ B⁻¹ * |d*(d*b)| := by
  refine ⟨linear_bound hB hx ha,?_,terminal_bound hB hz hb⟩
  rw [abs_triplet]
  exact pay_big hB hy (ha.trans (le_mul_of_one_le_right (abs_nonneg _)
    ((one_le_pow₀ hB).trans hb))) d

private theorem gauged_q {x d a b : ℝ} (hB : 1 ≤ B) (hx : |x| ≤ B)
    (hab : B^2 ≤ |d*a| * |d*b|) :
    |(0:ℝ)| ≤ B⁻¹ * |d*a*d| ∧ |d*x| ≤ B⁻¹ * |d*a*(d*(d*b))| ∧ |(0:ℝ)| ≤ B⁻¹ * |d*(d*b)| := by
  have hp := zero_lt_one.trans_le hB
  rw [abs_zero,abs_triplet]
  exact ⟨by positivity,pay_big hB hx hab d,by positivity⟩

theorem residual_ready {B H σ u w : ℝ} {a : Gp} {v : Fin 3 → ℝ} {r : Row}
    (hB : 8 ≤ B) (hH : B^24 ≤ H) (hs : σ*σ = 1) (hp : StoppedPoint B H a v)
    (h : ResidualInput B H a v r u w) :
    Residual r.cert B⁻¹ (selectField r (σ*stepSize B H r) a v) := by
  have hb : 1 ≤ B := by linarith only [hB]
  have hh : 0 ≤ H := (pow_nonneg (zero_le_one.trans hb) _).trans hH
  cases r
  case shear =>
    let d := σ*(H/B^4)
    change |d*a 1| ≤ B⁻¹*|d*a 0*(d*a 3)|
    rw [hp.unit,mul_one]
    exact linear_bound hb (hp.bound 1) (big_simple hb hH hs h)
  case terminal =>
    let d := σ*(H/B^4)
    change |d*a 4| ≤ B⁻¹*|(d*a 3)*(d*a 5)|
    rw [hp.unit,mul_one]
    exact terminal_bound hb (hp.bound 4) (big_simple hb hH hs h)
  case mixed =>
    let d := σ*(H/B^24)
    obtain ⟨hv,ha,hb',hu,hw⟩ := h
    change |d*v 0*d| ≤ B⁻¹*|d*v 2| ∧ (0:ℝ) = 0 ∧ (0:ℝ) = 0 ∧ |d*v 1| ≤ B⁻¹
    rw [abs_mul (d*v 0) d]
    exact ⟨pay_small hb hv (small_span hb hh hs ha hu) d,rfl,rfl,
      terminal_small hb (small_span hb hh hs hb' hw)⟩
  case mixedL =>
    have hb' := zero_lt_one.trans_le hb
    change |(0:ℝ)| ≤ B⁻¹*|(σ*(H/B^4)*v 0)*(σ*(H/B^4))|
    rw [abs_zero]
    positivity
  case mixedR =>
    let d := σ*(H/B^13)
    obtain ⟨hv,ha,hb',hu⟩ := h
    change |d*v 0*(d*(d*v 1))| ≤ B⁻¹*|d*v 2| ∧ (0:ℝ) = 0 ∧ (0:ℝ) = 0
    rw [abs_triplet]
    exact ⟨pay_small hb hv (small_product hb hh hs ha hb' hu) d,rfl,rfl⟩
  case mixedQ | mixedSmall =>
    obtain ⟨ha,hb',hu⟩ := h
    exact gauged_q hb (hp.mixed 2) (big_product hb hh hs ha hb' hu)
  case shearQ | terminalQ =>
    let d := σ*(H/B^4)
    obtain ⟨ha,hb',hu,hw⟩ := h
    change |d*a 1| ≤ B⁻¹*|d*a 0*(d*a 3)| ∧
      |d*a 2| ≤ B⁻¹*|d*a 0*(d*a 3*(d*a 5))| ∧ |d*a 4| ≤ B⁻¹*|d*a 3*(d*a 5)|
    rw [hp.unit,mul_one]
    exact original_q hb (hp.bound 1) (hp.bound 2) (hp.bound 4)
      (big_span hb hh hs ha hu) (big_span hb hh hs hb' hw)

#print axioms residual_ready
end PaperII.DChart
