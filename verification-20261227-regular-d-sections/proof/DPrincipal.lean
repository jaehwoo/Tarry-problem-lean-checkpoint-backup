import DThreshold

/-! I1499, I1528–1560 and II845. Principal rates at a stopped point
in the nine rows. The sample spacing and the principal rates may
have either sign. For the last row the first ratio uses u, even if u < 1. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.DChart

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
end PaperII.DChart
