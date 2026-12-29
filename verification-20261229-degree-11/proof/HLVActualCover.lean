import HLVSignificant
import HLVBranch

section
/-! I1499, I1528–1560 and II1592–1632. Principal rates at a stopped point
in the nine rows. The sample spacing and the principal rates may
have either sign. For the last row the first ratio uses u, even if u < 1. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.LVChart

def PrincipalInput (B H : ℝ) (a : Gp) (v : Fin 3 → ℝ) (r : Row) (u w : ℝ) : Prop :=
  match r with
  | .shear => 1 ≤ B*|a 0|
  | .shearQ => 1 ≤ B*|a 0| ∧ Span B H (a 5) w ∧ 1 ≤ w
  | .terminal => 1 ≤ B*|a 5|
  | .terminalQ => Span B H (a 0) u ∧ 1 ≤ u ∧ Span B H (a 5) w ∧ 1 ≤ w
  | .mixed => 1 ≤ B*|v 2|
  | .mixedL => Span B H (v 0) u ∧ 1 ≤ u
  | .mixedR => 1 ≤ B*|v 2| ∧ Span B H (v 1) w
  | .mixedQ | .mixedSmall => Span B H (v 0) u ∧ Span B H (v 1) w

theorem principal_ratio {P B H σ x u : ℝ} {n k : ℕ}
    (hP : 2 ≤ P) (hB : 8 ≤ B) (hpow : B = P^n)
    (hH : 0 < H) (hs : σ*σ = 1) (hk : k ≤ 24) (hu : 0 < u)
    (hlo : H*|x| ≤ B*u) (hhi : u ≤ B*(H*|x|)) :
    TwoSidedPowerBound P ((26*n:ℕ):ℝ) (σ*(H/B^k)*x/u) := by
  have hp : 0 < P := by linarith only [hP]
  have hb : 1 ≤ B := by linarith only [hB]
  have hb' : 0 < B := zero_lt_one.trans_le hb
  have b1 : 1 ≤ B^k := one_le_pow₀ hb
  have bk : 0 < B^k := zero_lt_one.trans_le b1
  have hn : P^((26*n:ℕ):ℝ) = B^26 := by
    rw [Real.rpow_natCast,hpow,Nat.mul_comm,pow_mul]
  have abs_sign : |σ| = 1 := by
    have eq := congrArg abs hs
    rw [abs_mul,abs_one] at eq
    nlinarith only [eq,abs_nonneg σ]
  have hq : |σ*(H/B^k)*x/u| = H*|x|/(B^k*u) := by
    rw [abs_div,abs_mul,abs_mul,abs_sign,one_mul,abs_div,
      abs_of_pos hH,abs_of_pos bk,abs_of_pos hu]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  apply TwoSidedPowerBound.of_window hp
  · rw [Real.rpow_neg hp.le,hn,hq,← one_div,
        div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    calc
      _ ≤ B^k*(B*(H*|x|)) := mul_le_mul_of_nonneg_left hhi bk.le
      _ = B^(k+1)*(H*|x|) := by rw [pow_succ,mul_assoc]
      _ ≤ B^26*(H*|x|) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by omega)) (by positivity)
      _ = _ := mul_comm _ _
  · rw [hn,hq,div_le_iff₀ (by positivity)]
    calc
      _ ≤ B*u := hlo
      _ ≤ B^26*u := by
        have h : B ≤ B^26 := by
          simpa only [pow_one] using pow_le_pow_right₀ hb (by decide : 1 ≤ 26)
        exact mul_le_mul_of_nonneg_right h hu.le
      _ ≤ B^26*(B^k*u) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hu.le b1) (by positivity)

theorem step_exponent (B H : ℝ) (r : Row) :
    ∃ k : ℕ, k ≤ 24 ∧ stepSize B H r = H/B^k := by
  cases r
  case mixed => exact ⟨24,le_rfl,rfl⟩
  case mixedR => exact ⟨13,by decide,rfl⟩
  all_goals exact ⟨4,by decide,rfl⟩

theorem principal_ready {P B H σ u w : ℝ} {n : ℕ} {a : Gp} {v : Fin 3 → ℝ} {r : Row}
    (hP : 2 ≤ P) (hB : 8 ≤ B) (hpow : B = P^n) (hH : B^24 ≤ H)
    (hs : σ*σ = 1) (hp : StoppedPoint B H a v) (hreg : r.regime (B^24) H u w)
    (h : PrincipalInput B H a v r u w) :
    ReferenceSize r P ((26*n:ℕ):ℝ) H u w (selectField r (σ*stepSize B H r) a v) := by
  have hb : 1 ≤ B := by linarith only [hB]
  have hH' : 0 < H := (zero_lt_one.trans_le (one_le_pow₀ hb)).trans_le hH
  let D := σ*stepSize B H r
  let ok := TwoSidedPowerBound P ((26*n:ℕ):ℝ)
  have estimate {x y : ℝ} (hy : 0 < y) (hl : H*|x| ≤ B*y) (hh : y ≤ B*(H*|x|)) :
      ok (D*x/y) := by
    obtain ⟨k,hk,eq⟩ := step_exponent B H r
    dsimp only [D]
    rw [eq]
    exact principal_ratio hP hB hpow hH' hs hk hy hl hh
  have significant {x : ℝ} (hx : |x| ≤ B) (hl : 1 ≤ B*|x|) : ok (D*x/H) := by
    refine estimate hH' ?_ ?_
    · rw [mul_comm B]
      exact mul_le_mul_of_nonneg_left hx hH'.le
    · rw [mul_left_comm B]
      exact le_mul_of_one_le_right hH'.le hl
  have un : ok (D/H) := by
    have h1 : |(1:ℝ)| ≤ B := by rw [abs_one]; exact hb
    have h2 : 1 ≤ B*|(1:ℝ)| := by rw [abs_one,mul_one]; exact hb
    simpa only [mul_one] using significant h1 h2
  have d3 : ok (D*a 3/H) := by rw [hp.unit,mul_one]; exact un
  have span_ratio {x y : ℝ} (hx : Span B H x y) (hy : 0 < y) : ok (D*x/y) :=
    estimate hy (hx.lo.trans (le_mul_of_one_le_left hy.le hb)) hx.hi
  have large_ratio {x y : ℝ} (hx : Span B H x y) (hy : 1 ≤ y) : ok (D*x/max 1 y) := by
    rw [max_eq_right hy]
    exact span_ratio hx (zero_lt_one.trans_le hy)
  cases r <;> simp only [PrincipalInput] at h
  · exact ⟨significant (hp.bound 0) h,d3⟩
  · exact ⟨significant (hp.bound 0) h.1,d3,large_ratio h.2.1 h.2.2⟩
  · exact ⟨d3,significant (hp.bound 5) h⟩
  · exact ⟨large_ratio h.1 h.2.1,d3,large_ratio h.2.2.1 h.2.2.2⟩
  · exact ⟨significant (hp.mixed 2) h,un⟩
  · exact ⟨large_ratio h.1 h.2,un⟩
  · exact ⟨significant (hp.mixed 2) h.1,un,span_ratio h.2 (zero_lt_one.trans_le hreg.1)⟩
  · exact ⟨span_ratio h.1 (zero_lt_one.trans_le hreg.1),un,
      span_ratio h.2 (zero_lt_one.trans_le hreg.2)⟩
  · have hw : 0 < w := zero_lt_one.trans_le hreg.2.1
    have hu : 0 < u := by
      by_contra! hn
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn hw.le))
        (zero_lt_one.trans_le hreg.2.2)
    exact ⟨span_ratio h.1 hu,un,span_ratio h.2 hw⟩

#print axioms principal_ratio
#print axioms step_exponent
#print axioms principal_ready
end PaperII.LVChart
end

/-! II1592–1632. Check the residual coordinates at the signed reference.
The last two rows only use the product of the two displacements. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.LVChart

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
#print axioms abs_step
#print axioms big_simple
#print axioms big_span
#print axioms big_product
#print axioms small_span
#print axioms small_product
#print axioms pay_big
#print axioms pay_small
#print axioms terminal_small
#print axioms abs_triplet
#print axioms linear_bound
#print axioms terminal_bound
#print axioms original_q
#print axioms gauged_q
end PaperII.LVChart
end

/-! I1510–1561 and II1592–1632. Select one of the nine comparisons
at the corrected anchor, retaining the actual displacement widths. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.LVChart

private theorem recover_width {B H x y u : ℝ} (hH : 0 ≤ H)
    (hs : Span B H y u) (hd : H*|x-y| ≤ B) : H*|x| ≤ u+B := by
  have ha := abs_add_le (x-y) y
  rw [sub_add_cancel] at ha
  have h := mul_le_mul_of_nonneg_left ha hH
  rw [mul_add] at h
  linarith only [h,hs.lo,hd]

private theorem factor_four {B : ℝ} (hB : 8 ≤ B) : 4*B ≤ B^24 := by
  have h : 1 ≤ B := by linarith only [hB]
  exact (show 4*B ≤ B^2 by nlinarith only [hB]).trans (pow_le_pow_right₀ h (by decide))

private theorem end_width {B H x u D : ℝ} (hB : 8 ≤ B) (hd : |D| ≤ H)
    (hx : H*|x| ≤ u+B) : 2*|D*x| ≤ B^24*max 1 u := by
  have hm : 1 ≤ max 1 u := le_max_left _ _
  have hb : 1 ≤ B := by linarith only [hB]
  have hu : u ≤ B*max 1 u :=
    (le_max_right _ _).trans (le_mul_of_one_le_left (zero_le_one.trans hm) hb)
  have hb' : B ≤ B*max 1 u := le_mul_of_one_le_right (zero_le_one.trans hb) hm
  rw [abs_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (factor_four hB) (zero_le_one.trans hm))
  linarith only [hu,hb',hx,mul_le_mul_of_nonneg_right hd (abs_nonneg x)]

theorem initial_ready {B H σ u w : ℝ} {a : Gp} {v : Fin 3 → ℝ}
    (hB : 8 ≤ B) (hH : B^24 ≤ H) (hs : σ*σ = 1) (hp : StoppedPoint B H a v)
    (hu : H*|a 0| ≤ u+B) (hw : H*|a 5| ≤ w+B) (r : Row) :
    InitialBox (B^24) H u w ((σ*stepSize B H r) • a) ∧ InitialGauge r (B^24) a := by
  have hb : 1 ≤ B := by linarith only [hB]
  have hh : 0 ≤ H := (pow_nonneg (zero_le_one.trans hb) _).trans hH
  let D := σ*stepSize B H r
  have hd : |D| ≤ H := by
    obtain ⟨hpos,hmax⟩ := spacing_bounds hB hH r
    rw [show D = σ*stepSize B H r from rfl,abs_signed hs hpos.le]
    exact hmax.trans (div_le_self hh (one_le_pow₀ hb))
  have small (i : Fin 6) : 2*|a i| ≤ B^24 := by
    linarith only [hp.bound i,hB,factor_four hB]
  have central (i : Fin 6) : 2*|D*a i| ≤ B^24*H := by
    rw [abs_mul,mul_comm |D|,← mul_assoc]
    exact mul_le_mul (small i) hd (abs_nonneg _) (by positivity)
  exact ⟨⟨end_width hB hd hu,central 1,central 2,central 3,central 4,end_width hB hd hw⟩,
    fun _ => ⟨small 1,small 4⟩⟩

/-- Split on the significant shear, terminal or mixed rate.
The mixed branch uses the product threshold even when the first mixed
displacement is zero or below one. -/
theorem choose_ready {P B H σ u w u' w' : ℝ} {n : ℕ} {a : Gp} {v : Fin 3 → ℝ}
    (hP : 2 ≤ P) (hB : 8 ≤ B) (hpow : B = P^n) (hH : B^24 ≤ H) (hs : σ*σ = 1)
    (hp : StoppedPoint B H a v) (hu : Span B H (a 0) u) (hw : Span B H (a 5) w)
    (hu' : Span B H (v 0) u') (hw' : Span B H (v 1) w') :
    ∃ r u₀ w₀, Ready P B H σ n a v r u₀ w₀ ∧
      (if r.gauged then u₀=u' ∧ w₀=w' else u₀=u ∧ w₀=w) := by
  have hb : 1 ≤ B := by linarith only [hB]
  have hh : 0 ≤ H := (pow_nonneg (zero_le_one.trans hb) _).trans hH
  have hc : 1 ≤ B^24 := one_le_pow₀ hb
  have ht : 1 ≤ B^20 := one_le_pow₀ hb
  have hT : B^20 ≤ B^24 := pow_le_pow_right₀ hb (by decide)
  have make {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
      (hx' : x ≤ B^24*H) (hy' : y ≤ B^24*H)
      (h0 : H*|a 0| ≤ x+B) (h5 : H*|a 5| ≤ y+B) (r : Row)
      (hg : r.regime (B^24) H x y) (hp' : PrincipalInput B H a v r x y)
      (hr : ResidualInput B H a v r x y) : Ready P B H σ n a v r x y := by
    obtain ⟨hbox,hgauge⟩ := initial_ready hB hH hs hp h0 h5 r
    exact ⟨hx,hy,hx',hy',hg,hbox,hgauge,principal_ready hP hB hpow hH hs hp hg hp',
      residual_ready hB hH hs hp hr⟩
  obtain ⟨u0,ub,um⟩ := hu.bounds hB hH (hp.bound 0)
  obtain ⟨w0,wb,wm⟩ := hw.bounds hB hH (hp.bound 5)
  have build := make u0 w0 ub wb
    (hu.lo.trans (le_add_of_nonneg_right (zero_le_one.trans hb)))
    (hw.lo.trans (le_add_of_nonneg_right (zero_le_one.trans hb)))
  rcases hp.significant with ha | hz | hx
  · have hu₁ := (hu.large hB hH ha).1
    rcases Row.first_shear_split (w:=w) hc hT um with ⟨_,hr⟩ | ⟨hw₁,hr⟩
    · exact ⟨.shear,u,w,build .shear hr ha ha,by simp [Row.gauged]⟩
    · exact ⟨.shearQ,u,w,build .shearQ hr ⟨ha,hw,ht.trans hw₁.le⟩
        ⟨hu,hw,hu₁,hw₁.le⟩,by simp [Row.gauged]⟩
  · obtain ⟨hw₁,hw₂⟩ := hw.large hB hH hz
    rcases Row.terminal_split (u:=u) hc hT wm hw₂ with ⟨_,hr⟩ | ⟨hu₁,hr⟩
    · exact ⟨.terminal,u,w,build .terminal hr hz hz,by simp [Row.gauged]⟩
    · exact ⟨.terminalQ,u,w,build .terminalQ hr ⟨hu,ht.trans hu₁.le,hw,ht.trans hw₁⟩
        ⟨hu,hw,hu₁.le,hw₁⟩,by simp [Row.gauged]⟩
  · obtain ⟨u0',ub',_⟩ := hu'.bounds hB hH (hp.mixed 0)
    obtain ⟨w0',wb',_⟩ := hw'.bounds hB hH (hp.mixed 1)
    have build' := make u0' w0' ub' wb'
      (recover_width hh hu' hp.shear) (recover_width hh hw' hp.terminal)
    rcases Row.mixed_exhaustion (u:=u') (w:=w') (H:=H) hc hT ht hT ht hT with
      ⟨hu₁,hw₁,hr⟩ | ⟨hu₁,_,hr⟩ | ⟨_,huw,hr⟩ | ⟨_,huw,hr|hr⟩
    · exact ⟨.mixed,u',w',build' .mixed hr hx ⟨hx,hu',hw',hu₁,hw₁⟩,by simp [Row.gauged]⟩
    · exact ⟨.mixedL,u',w',build' .mixedL hr ⟨hu',ht.trans hu₁.le⟩ trivial,
        by simp [Row.gauged]⟩
    · exact ⟨.mixedR,u',w',build' .mixedR hr ⟨hx,hw'⟩ ⟨hx,hu',hw',huw⟩,
        by simp [Row.gauged]⟩
    · exact ⟨.mixedQ,u',w',build' .mixedQ hr ⟨hu',hw'⟩ ⟨hu',hw',huw.le⟩,
        by simp [Row.gauged]⟩
    · exact ⟨.mixedSmall,u',w',build' .mixedSmall hr ⟨hu',hw'⟩ ⟨hu',hw',huw.le⟩,
        by simp [Row.gauged]⟩

#print axioms initial_ready
#print axioms choose_ready
#print axioms recover_width
#print axioms factor_four
#print axioms end_width
end PaperII.LVChart
end
end

section
/-! Select a common spacing by row. The input at the corrected anchor
has no estimates on the normalized path away from that point. -/
noncomputable section
open Set PaperI PaperI.OriginalNets PaperI.GlobalChart
open PaperI.RegularSectionDifferential PaperI.RegularArcExpressions
open PaperI.ShellAssembly PaperI.RegularOrdinarySheets
namespace PaperII.LVChart

def diagPower (n : ℕ) : ℝ := ((26*n:ℕ):ℝ) + ((26*n:ℕ):ℝ) + ((26*n:ℕ):ℝ)

theorem small_error {P B : ℝ} {K n : ℕ} (hP : 2 ≤ P) (hp : B = P^n) (hn : K+13 ≤ n) :
    0 ≤ B⁻¹ ∧ 3*B⁻¹ ≤ 1 ∧ 6000*B⁻¹ ≤ P^(-(K:ℝ)) := by
  have h : 1 ≤ P := by linarith
  have h0 : 0 < P := by linarith
  have h1 : (6000:ℝ) ≤ P^13 :=
    (by norm_num : (6000:ℝ) ≤ 2^13).trans (pow_le_pow_left₀ (by norm_num) hP _)
  have h2 : 6000*P^K ≤ B := calc
    _ ≤ P^13*P^K := by gcongr
    _ = P^(K+13) := by rw [pow_add,mul_comm]
    _ ≤ B := hp.symm ▸ pow_le_pow_right₀ h hn
  have h3 : 6000 ≤ B := (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ h : 1 ≤ P^K)).trans h2
  have h4 : 0 < B := by linarith
  refine ⟨by positivity,?_,?_⟩
  · rw [← div_eq_mul_inv,div_le_iff₀ h4]
    linarith
  · rw [Real.rpow_neg h0.le,Real.rpow_natCast,← div_eq_mul_inv,← one_div,div_le_div_iff₀ h4 (by positivity)]
    simpa using h2

theorem ready_anchor {P B H σ u w : ℝ} {K n : ℕ} {a : Gp} {v : Fin 3 → ℝ} {r : Row}
    (hP : 2 ≤ P) (hp : B = P^n) (hn : K+13 ≤ n) (hr : Ready P B H σ n a v r u w) :
    AnchorComparison r K (n*24) P (diagPower n) H u w (σ*stepSize B H r) B⁻¹ a v := by
  obtain ⟨_,_,_,_,hreg,hbox,hg,hsize,hres⟩ := hr
  have he := small_error hP hp hn
  have eq : P^(n*24) = B^24 := by rw [pow_mul,hp]
  exact ⟨eq.symm ▸ hbox,eq.symm ▸ hg,⟨_,reference_size hP (by positivity) hreg hsize,
    residual_close he.1 hres⟩,he⟩

variable {R M U P B σ : ℝ} {b : Five 11} {k r N n m e : ℕ}
    {F : Family b R M r N U} {l : F.Labels} {x : Base 11} {z : Gp}
    {f : ℝ → Gp} {ψ : ℝ → ℝ}

theorem OnJetSlot.short_rates (hslot : OnJetSlot F l x z e m σ f ψ) (hb : b.1.index = 3)
    (hr : 1 ≤ r) (hs : σ*σ = 1) (hP : 2 ≤ P) (hpow : B = P^n)
    (hB : 8 ≤ B) (hU : |U| ≤ B) (hH : B^24 ≤ (2:ℝ)^e) (hn : k+13 ≤ n)
    (hready : let A := F.A l.1
              let j := l.2.1.1
              let h := l.2.1.2.1
              ∃ ρ u w, Ready P B ((2:ℝ)^e) σ n (slotRate A j h x (ψ 0))
                (extrasAt A j h x (ψ 0)) ρ u w) :
    ShortRates k (n*24) (diagPower n) P ((2:ℝ)^e) (stepSize B ((2:ℝ)^e)) f := by
  obtain ⟨ρ,u,w,hready⟩ := hready
  have href := ready_anchor hP hpow hn hready
  obtain ⟨hu,hw,h₁,h₂,hreg,_⟩ := hready
  let δ := stepSize B ((2:ℝ)^e) ρ
  have hd : 0 < δ := (spacing_bounds hB hH ρ).1
  obtain ⟨hlen,he⟩ := short_enough hB hH hs hU ρ
  obtain ⟨t,d,y,p,q,_,hc,hj,_,_,hv⟩ := hslot.velocity hb hd hlen
  have eq : P^(n*24) = B^24 := by rw [pow_mul,hpow]
  rw [← eq] at h₁ h₂ hreg
  refine ⟨ρ,u,w,hd,hlen,hu,hw,h₁,h₂,hreg,?_⟩
  let A := F.A l.1
  let j := l.2.1.1
  let i := l.2.1.2.1
  let a := fun s => slotRate A j i x (ψ (δ*s))
  let v := fun s => extrasAt A j i x (ψ (δ*s))
  have hh : AnchorComparison ρ k (n*24) P (diagPower n) ((2:ℝ)^e) u w (σ*δ) B⁻¹ (a 0) (v 0) := by
    simpa only [a,v,mul_zero] using href
  apply transfer_rates (p:=fun s => ratePrime A j i x (ψ (δ*s))) hP (by positivity) hreg hh
  · exact hv.body
  · exact fun s h i => hv.observed_step s h (.inl i) 0
  · intro s h i'
    simp only [a,mul_zero]
    exact hj.rate_rel hv hr he s h i'
  · intro s h i'
    simp only [v,mul_zero]
    exact hj.mixed_rel hv hr he s h i'
  · intro s h
    have hz := hc.2.2.2.2.1.normalized _ (hv.member s h)
    rw [hb] at hz
    exact mixed_at A j i x hz ρ (σ*δ)

#print axioms small_error
#print axioms ready_anchor
#print axioms OnJetSlot.short_rates
end PaperII.LVChart
end

/-! II1592–1632. Every actual allocation on a long d branch supplies
the same reference level grid per row. No partition of the coefficient
event by a new choice of labels is made. -/
noncomputable section
open Set PaperI PaperI.OriginalNets PaperI.GlobalChart
open PaperI.RegularSectionDifferential PaperI.RegularArcExpressions
open PaperI.ShellAssembly PaperI.RegularOrdinarySheets
namespace PaperII.LVChart

variable {R M U P B σ : ℝ} {b : Five 11} {k r N n m e : ℕ}
    {F : Family b R M r N U} {l : F.Labels} {x : Base 11} {z : Gp}
    {f : ℝ → Gp} {ψ : ℝ → ℝ}

def LongPoints (R U B : ℝ) (r e : ℕ) : Prop :=
  ∀ {M : ℝ} {b : Five 11} {q : Fin 5 → ℝ}
    (A : Sheet b R M q) (j : Fin 6) (h : Fin (A.F j).C.count)
    (t : Fin ((A.T j h).n+1)) (x : Base 11) (I : Set ℝ),
    b.1.index = 3 → AllJets A j h x r U e I → SlotEstimate A j h t x r U e I →
    ∀ y ∈ I, StoppedPoint B ((2:ℝ)^e) (slotRate A j h x y) (extrasAt A j h x y)

theorem OnJetSlot.from_stop (hslot : OnJetSlot F l x z e m σ f ψ) (hb : b.1.index = 3)
    (hr : 1 ≤ r) (hs : σ*σ = 1) (hP : 2 ≤ P) (hpow : B = P^n)
    (hB : 8 ≤ B) (hU : |U| ≤ B) (hH : B^24 ≤ (2:ℝ)^e) (hn : k+13 ≤ n)
    (hst : LongPoints R U B r e) :
    ShortRates k (n*24) (diagPower n) P ((2:ℝ)^e) (stepSize B ((2:ℝ)^e)) f := by
  apply hslot.short_rates hb hr hs hP hpow hB hU hH hn
  obtain ⟨t,d,_,y,p,q,_,_,_,hc,hj,_,_,hψ,_⟩ := hslot
  have hy : ψ 0 ∈ Icc (min p q) (max p q) := by rw [hψ]; exact hc.2.2.1
  have hp := hst _ _ _ t _ _ hb hj hc.2.2.2.2.1 _ hy
  have hU' := (le_abs_self _).trans hU
  obtain ⟨ρ,u,w,hready,_⟩ := choose_ready hP hB hpow hH hs hp
    (hj.rate_span hU' _ hy 0) (hj.rate_span hU' _ hy 5)
    (hj.mixed_span hU' _ hy 0) (hj.mixed_span hU' _ hy 1)
  exact ⟨ρ,u,w,hready⟩

theorem section_cover (samples : ℕ) {κ ρ : Type} {Q L : ℝ} {g₀ E : ℕ}
    {G : ∀ b : Five 11, Family b (P^g₀) M r N U} {A : Universal G L}
    {q : κ → ρ} {ℓ : ρ → Fin 3 → ℝ} {g : κ → Gp}
    {S : Set (CoefficientSpace 11)} {sub : CoefficientSpace 11 → κ → Prop} {j : κ}
    (hr : 1 ≤ r) (hP : 2 ≤ P) (hQ : P ≤ Q) (hpow : B = P^n)
    (hB : 8 ≤ B) (hU : |U| ≤ B) (hH : B^24 ≤ (2:ℝ)^e) (hn : k+13 ≤ n)
    (hE : n*24 ≤ E) (ha : ∀ b, (G b).agenda = mixedAgenda 11)
    (hst : LongPoints (P^g₀) U B r e) (hd : DSelected A q ℓ g S sub j e) :
    LeftCover k g₀ (9+3*(n*24)+n*24+n*24) E (n*24+2) (diagPower n+2) P Q
      ((2:ℝ)^e) (rqPart A q ℓ g S sub j e) := by
  apply assigned_jet_cover (m:=samples) hP hQ (by omega) hE ha
  refine ⟨hd,stepSize B ((2:ℝ)^e),?_⟩
  intro Y _ X b l hb _ _ σ f ψ ht hs
  exact hs.from_stop hb hr ht.sign hP hpow hB hU hH hn hst

#print axioms OnJetSlot.from_stop
#print axioms section_cover
end PaperII.LVChart
end

/-! Long original-frame cover on the actual regular d allocation.
All size exponents depend only on the common preparation and the nine
finite determinants. The coefficient phase may vary inside a fixed bin. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.ElevenD
open scoped Classical
namespace PaperII.LVChart

variable {κ ρ : Type} {r N : ℕ} {K M U L : ℝ} {G : ∀ b : Five 11, Family b K M r N U}

theorem selected_of_branch (A : Universal G L) (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ)
    (g : κ → Gp) (S : Set (CoefficientSpace 11)) (sub : CoefficientSpace 11 → κ → Prop)
    (j : κ) (e : ℕ)
    (hd : ∀ Y ∈ S, sub Y j → dBranch A (ℓ (q j)) (g j) Y) :
    DSelected A q ℓ g S sub j e := by
  rintro Y ⟨hy,hsub,⟨i,t,l⟩,⟨_,hx⟩,hl⟩
  obtain ⟨b,hb,hx'⟩ := hd Y hy hsub
  have he := ((A.unique _).mp (A.legal _ _ hx').1).unique (A.valid_mode t l _ hx) hx'
  subst t
  exact ⟨b,l,hb,hx,hl⟩

def needed (k g : ℕ) := max (k+13) (significantExponent g)

theorem actual_long_points {k e g : ℕ} {P : ℝ} {C : Five 11 → ℝ}
    (hP : 2 ≤ P) (hK : 1 ≤ K) (hU : 0 ≤ U) (hr : 1 ≤ r)
    (hc : ComparisonBound 11 r K U C (P^g))
    (hH : (P^(needed k g))^24 ≤ (2:ℝ)^e) :
    LongPoints K U (P^(needed k g)) r e := by
  intro _ _ _ _ _ _ _ _ _ hb hj hest y hy
  exact hj.long_stopped hest (@stopped_lower) hc hb hK hP hr hU
    (le_max_right _ _) hH y hy

def boxPower (n : ℕ) := 9 + 3*(n*24) + n*24 + n*24

theorem actual_cover {k e E : ℕ} {P Q δ τ β : ℝ} {T : Parameters 11}
    {m a b v : ℕ} {F : Charts T r a P δ} {A : Universal F (P^a)}
    {q : κ → ρ} {ℓ : ρ → Fin 3 → ℝ} {g : κ → Gp}
    {S : Set (CoefficientSpace 11)} {sub : CoefficientSpace 11 → κ → Prop} {j : κ}
    (hP : 2 ≤ P) (hQ : P ≤ Q) (hr : 1 ≤ r) (hU : 0 ≤ T.width)
    (hres : Result T (mixedAgenda 11) r m a b v 24 τ β P δ F A)
    (hd : ∀ Y ∈ S, sub Y j → dBranch A (ℓ (q j)) (g j) Y)
    (hE : needed k T.chartPower * 24 ≤ E)
    (hH : P^(needed k T.chartPower * 24) ≤ (2:ℝ)^e) :
    let n := needed k T.chartPower
    LeftCover k T.grid (boxPower n) E (n*24+2) (diagPower n+2) P Q
      ((2:ℝ)^e) (rqPart A q ℓ g S sub j e) := by
  intro n
  rw [pow_mul] at hH
  have hn : k+13 ≤ n := le_max_left _ _
  have h8 : 8 ≤ P^n := calc
    _ ≤ P^3 := (by norm_num : (8:ℝ) ≤ 2^3).trans (pow_le_pow_left₀ (by norm_num) hP _)
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  exact section_cover m hr hP hQ rfl h8
    ((abs_of_nonneg hU).le.trans (significant_width hres.compare hP (le_max_right _ _)))
    hH hn hE (fun b => (hres.roster b).1)
    (actual_long_points hP (one_le_pow₀ (by linarith)) hU hr hres.compare hH)
    (selected_of_branch A q ℓ g S sub j e hd)

#print axioms selected_of_branch
#print axioms actual_long_points
#print axioms actual_cover
end PaperII.LVChart
end
end
