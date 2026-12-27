import SXTCalibrate
import TRequest

/-! II1362–1366, II1388–1392. The mixed determinant already pays for the largest
original box. The two other tests leave slack before the net union. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (RefRates signed_spacing pay Valid stretch)
namespace PaperII.SFChart

variable {B H r u v σ : ℝ}

private theorem paid {G : ℝ} {d j : ℕ} (hB : 8 ≤ B) (hG : 0 ≤ G)
    (h : H^175 ≤ B^d*G) (hj : 150+d+j ≤ 20000) :
    H^175/B^20000 * 2^150 ≤ G/B^j := by
  rw [div_mul_eq_mul_div, mul_comm (H^175)]
  apply pay (d:=150+d) (show 1 ≤ B by linarith) hG _ hj
  rw [pow_add,mul_assoc]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^150)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) (show 2 ≤ B by linarith) 150) (by positivity)

theorem pay_mixed (hB : 8 ≤ B) (hH : 0 < H) (hr : H ≤ B*r) (hr0 : 0 < r) :
    H^175/B^20000 * 2^150 ≤ r^76*H^99/(B^5)^175 := by
  rw [← pow_mul]
  apply paid (d:=76) hB (by positivity) _ (by decide)
  calc
    H^175 = H^76*H^99 := by ring
    _ ≤ (B*r)^76*H^99 := by gcongr
    _ = _ := by ring

theorem pay_ordered (hB : 8 ≤ B) (hH : 1 ≤ H) (hv : H ≤ B*v) (hv0 : 0 < v) :
    H^175/B^20000 * 2^150 ≤ v^80*H^151/(B^18)^231 := by
  rw [← pow_mul]
  apply paid (d:=80) hB (by positivity) _ (by decide)
  calc
    H^175 ≤ H^231 := pow_le_pow_right₀ hH (by decide)
    _ = H^80*H^151 := by ring
    _ ≤ (B*v)^80*H^151 := by gcongr
    _ = _ := by ring

theorem pay_cubic (hB : 8 ≤ B) (hH : 1 ≤ H) (hu : 1 ≤ u) (hr : 0 < r)
    (hru : H^2 ≤ r*u) :
    H^175/B^20000 * 2^150 ≤ r^92*H^30*u^129/(B^5)^380 := by
  rw [← pow_mul]
  apply paid (d:=0) hB (by positivity) _ (by decide)
  calc
    H^175 ≤ H^214 := pow_le_pow_right₀ hH (by decide)
    _ = (H^2)^92 * H^30 * 1 := by ring
    _ ≤ (r*u)^92 * H^30 * u^37 := mul_le_mul
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg H) hru _) (by positivity))
      (one_le_pow₀ hu) zero_le_one (by positivity)
    _ = _ := by ring

def step (c : Test) (B H : ℝ) := H / stretch c.flow B
theorem choose_test {p : RefRates} (hB : 8 ≤ B) (hH : B ≤ H)
    (hs : σ*σ = 1) (hp : Valid B p) :
    ∃ c : Test, ∃ G : ℝ, ReadyTest c p (σ*step c B H) B G ∧ H^175/B^20000*2^150 ≤ G := by
  have b : 1 ≤ B := by linarith
  have h : 1 ≤ H := b.trans hH
  have h0 := zero_lt_one.trans_le h
  have b0 := zero_lt_one.trans_le b
  have hs₀ : H ≤ B*p.r H ∨ H ≤ B*p.v H := by
    unfold RefRates.r RefRates.v
    rcases hp.2.2.2 with ha | hc
    · left
      rw [mul_left_comm]
      exact le_mul_of_one_le_right h0.le ha
    · right
      rw [mul_left_comm]
      exact le_mul_of_one_le_right h0.le hc
  rcases hs₀ with ha | hv
  · have hr := pos_of_mul_pos_right (h0.trans_le ha) b0.le
    have hd := signed_spacing Test.mixed.flow hB hH hs
    exact ⟨.mixed,_,calibrateM h0 (L:=B^5) hd.1 hd.2.2.2.2 hr, pay_mixed hB h0 ha hr⟩
  have hv0 := pos_of_mul_pos_right (h0.trans_le hv) b0.le
  by_cases hs' : B*|p.a| *p.U H ≤ B^18*p.v H
  · have hd := signed_spacing Test.ordered.flow hB hH hs
    exact ⟨.ordered,_,calibrateP h0 (L:=B^18) hd.1 hd.2.2.2.2 b0 hv0 hs', pay_ordered hB h hv hv0⟩
  have ht := lt_of_not_ge hs'
  have hu : 1 < p.U H := by
    by_contra! hx
    apply not_le.mpr ht
    have h1 := (one_le_div b0 |>.mpr hH).trans ((div_le_iff₀ b0).mpr
      (hv.trans_eq (mul_comm B _)))
    calc
      _ ≤ B*B*1 := mul_le_mul (mul_le_mul_of_nonneg_left hp.1 b0.le) hx (zero_le_one.trans (le_max_left _ _)) (by positivity)
      _ = B^2*1 := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ b (by decide)) h1 zero_le_one (by positivity)
  have he : p.U H = p.u H := max_eq_right (le_of_not_ge fun hx =>
    not_le.mpr hu (max_le le_rfl hx))
  rw [he] at ht hu
  have steady : B*B^5*H*p.v H ≤ p.r H*p.u H := by
    have h₁ : B^6*p.v H ≤ |p.a| *p.u H := by
      apply le_of_mul_le_mul_left _ b0
      rw [← mul_assoc,← pow_succ',← mul_assoc B]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ b (by decide : 7 ≤ 18)) hv0.le).trans ht.le
    unfold RefRates.r
    rw [← pow_succ',mul_comm (B^6),mul_assoc H,mul_assoc H]
    exact mul_le_mul_of_nonneg_left h₁ h0.le
  have hru : H^2 ≤ p.r H*p.u H := by
    calc
      H^2 = H*H := sq H
      _ ≤ H*(B*p.v H) := mul_le_mul_of_nonneg_left hv h0.le
      _ = B*1*H*p.v H := by ring
      _ ≤ _ := le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (one_le_pow₀ b) b0.le)
        h0.le) hv0.le) steady
  have hδ := zero_lt_one.trans hu
  have hr := pos_of_mul_pos_left ((pow_pos h0 2).trans_le hru) hδ.le
  have hd := signed_spacing Test.cubic.flow hB hH hs
  exact ⟨.cubic,_,calibrateC h0 (L:=B^5) hd.1 hd.2.2.2.2 b0 hr hδ steady,
    pay_cubic hB h hu.le hr hru⟩

#print axioms paid
#print axioms pay_mixed
#print axioms pay_ordered
#print axioms pay_cubic
#print axioms choose_test
end PaperII.SFChart
