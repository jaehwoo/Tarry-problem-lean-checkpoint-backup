import HLRScale
import TCalibration
import TRequest

/-! II1592–1632. The signed short clock changes the source scales
before comparing the three degree-11 minors. The cubic row sum in z is 767,
so a factor |w|^234 occurs in the numerator. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (RefRates Centre nonzero_clock)
open PaperII.LRChart
namespace PaperII.LFChart

inductive Test | mixed | ordered | cubic
  deriving DecidableEq, Fintype

def Test.cert : Test → Model
  | .mixed => .Mf
  | .ordered => .Pf
  | .cubic => .Cf

def Test.flow : Test → PaperII.FChart.Model
  | .mixed => .M5
  | .ordered => .P4
  | .cubic => .C4

def ReadyTest (c : Test) (p : RefRates) (w B G : ℝ) :=
  ∃ x y : ℝ, x ≠ 0 ∧ y ≠ 0 ∧ w ≠ 0 ∧
    Centre c.flow B (w*y/x*p.a) (w^2/x*p.c) (w^2/y*p.d) ∧ G ≤ |c.cert.factor x y w|

variable {x y H B L w : ℝ} {p : RefRates}

theorem factorM (hw : w ≠ 0) (hx : x ≠ 0) :
    |Model.factor .Mf x 1 w| = |x|^549*|w|^756 := by
  have he : Model.factor .Mf x 1 w = x^549*w^756 := by
    change x^1001*1^1001*w^1001 / (x^452*1^1550*w^245) = _
    field_simp
    ring
  rw [he,abs_mul,abs_pow,abs_pow]

theorem factorP (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0) :
    |Model.factor .Pf x y w| = |x|^581*|w|^564 := by
  have he : Model.factor .Pf x y w = x^581*w^564 := by
    change x^1001*y^1001*w^1001 / (x^420*y^1001*w^437) = _
    field_simp
    ring
  rw [he,abs_mul,abs_pow,abs_pow]

theorem factorC (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0) :
    |Model.factor .Cf x y w| = |x|^585*|y|^418*|w|^234 := by
  have he : Model.factor .Cf x y w = x^585*y^418*w^234 := by
    change x^1001*y^1001*w^1001 / (x^416*y^583*w^767) = _
    field_simp
    ring
  rw [he,abs_mul,abs_mul,abs_pow,abs_pow,abs_pow]

theorem calibrateM (hH : 0 < H) (hL : 0 < L) (hw : |w| = H/L)
    (ha : 0 < p.r H) :
    ReadyTest .mixed p w B ((p.r H)^549 * H^756/L^1305) := by
  have hz := nonzero_clock hH hL hw
  have hα : p.a ≠ 0 := abs_pos.mp (pos_of_mul_pos_right ha hH.le)
  refine ⟨w*p.a,1,mul_ne_zero hz hα,one_ne_zero,hz,?_,?_⟩
  · change w*1/(w*p.a)*p.a = 1
    field_simp
  · rw [Test.cert,factorM hz (mul_ne_zero hz hα),abs_mul,hw,RefRates.r]
    exact le_of_eq (by ring)
theorem calibrateP (hH : 0 < H) (hL : 0 < L) (hw : |w| = H/L)
    (hB : 0 < B) (hc : 0 < p.v H)
    (hs : B*|p.a| * p.U H ≤ L*p.v H) :
    ReadyTest .ordered p w B ((p.v H)^581 * H^1145/L^1726) := by
  have hz := nonzero_clock hH hL hw
  have hχ : p.c ≠ 0 := abs_pos.mp (pos_of_mul_pos_right hc hH.le)
  have hU : 0 < p.U H := zero_lt_one.trans_le (le_max_left _ _)
  have hx := mul_ne_zero (pow_ne_zero 2 hz) hχ
  have hy : p.U H / L^2 ≠ 0 := by positivity
  refine ⟨w^2*p.c,p.U H/L^2,hx,hy,hz,?_,?_⟩
  · refine ⟨?_,?_,?_⟩
    · rw [abs_mul,abs_div,abs_mul,abs_mul,abs_pow,abs_of_pos (div_pos hU (pow_pos hL 2)),hw]
      have ho : 0 < |p.c| := abs_pos.mpr hχ
      unfold RefRates.v at hs
      field_simp
      rw [div_le_div_iff₀ (by positivity) hB]
      nlinarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ H*L^2 by positivity)]
    · field_simp
    · rw [abs_mul,abs_div,abs_pow,hw,abs_of_pos (div_pos hU (pow_pos hL 2))]
      have hm : H^2*|p.d| ≤ p.U H := le_max_right _ _
      field_simp
      exact (div_le_one hU).mpr hm
  · rw [Test.cert,factorP hx hy hz,abs_mul,abs_pow,hw,RefRates.v]
    exact le_of_eq (by ring)
theorem calibrateC (hH : 0 < H)
    (hL : 0 < L) (hw : |w| = H/L) (hB : 0 < B) (ha : 0 < p.r H) (hd : 0 < p.u H)
    (hs : B*L*H*p.v H ≤ p.r H*p.u H) :
    ReadyTest .cubic p w B ((p.r H)^585*(p.u H)^1003*H^234/L^2825) := by
  have hz := nonzero_clock hH hL hw
  have hα : p.a ≠ 0 := abs_pos.mp (pos_of_mul_pos_right ha hH.le)
  have hδ : p.d ≠ 0 := abs_pos.mp (pos_of_mul_pos_right hd (sq_nonneg H))
  have hx : w^3*p.a*p.d ≠ 0 := by positivity
  have hy : w^2*p.d ≠ 0 := by positivity
  refine ⟨w^3*p.a*p.d,w^2*p.d,hx,hy,hz,?_,?_⟩
  · have h1 : w*(w^2*p.d)/(w^3*p.a*p.d)*p.a = 1 := by field_simp; ring
    have h2 : |w^2/(w^3*p.a*p.d)*p.c| ≤ B⁻¹ := by
      rw [abs_mul,abs_div,abs_mul,abs_mul,abs_pow,abs_pow,hw]
      have ho := abs_pos.mpr hα
      have ho' := abs_pos.mpr hδ
      unfold RefRates.v RefRates.r RefRates.u at hs
      rw [show B*L*H*(H*|p.c|) = H^2*(B*L*|p.c|) by ring,
        show H*|p.a| * (H^2*|p.d|) = H^2*(H*|p.a| * |p.d|) by ring] at hs
      have hh := le_of_mul_le_mul_left hs (pow_pos hH 2)
      field_simp
      rw [div_le_div_iff₀ (by positivity) hB]
      nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ H^2*L^2 by positivity)]
    have h3 : w^2/(w^2*p.d)*p.d = 1 := by field_simp
    exact ⟨h1,h2,h3⟩
  · rw [Test.cert,factorC hx hy hz]
    simp only [abs_mul,abs_pow,hw,RefRates.u,RefRates.r]
    exact le_of_eq (by field_simp; ring)
#print axioms factorM
#print axioms factorP
#print axioms factorC
#print axioms calibrateM
#print axioms calibrateP
#print axioms calibrateC
end PaperII.LFChart
end

/-! II1592–1632. The mixed determinant already pays for the largest
original box. The two other tests leave slack before the net union. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (RefRates signed_spacing Valid stretch)
namespace PaperII.LFChart

variable {B H r u v σ : ℝ}

private theorem pay_budget {d j budget : ℕ} {A C : ℝ} (hB : 1 ≤ B) (hC : 0 ≤ C)
    (h : A ≤ B^d*C) (hj : d+j ≤ budget) : A/B^budget ≤ C/B^j := by
  have b := zero_lt_one.trans_le hB
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ B^d*C*B^j := mul_le_mul_of_nonneg_right h (by positivity)
    _ = C*B^(d+j) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hj) hC

#print axioms pay_budget

private theorem paid {G : ℝ} {d j : ℕ} (hB : 8 ≤ B) (hG : 0 ≤ G)
    (h : H^1305 ≤ B^d*G) (hj : 7800+d+j ≤ 40000) :
    H^1305/B^40000 * 2^7800 ≤ G/B^j := by
  rw [div_mul_eq_mul_div, mul_comm (H^1305)]
  apply pay_budget (d:=7800+d) (show 1 ≤ B by linarith) hG _ hj
  rw [pow_add,mul_assoc]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^7800)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) (show 2 ≤ B by linarith) 7800) (by positivity)

theorem pay_mixed (hB : 8 ≤ B) (hH : 0 < H) (hr : H ≤ B*r) (hr0 : 0 < r) :
    H^1305/B^40000 * 2^7800 ≤ r^549*H^756/(B^5)^1305 := by
  rw [← pow_mul]
  apply paid (d:=549) hB (by positivity) _ (by decide)
  calc
    H^1305 = H^549*H^756 := by ring
    _ ≤ (B*r)^549*H^756 := by gcongr
    _ = _ := by ring

theorem pay_ordered (hB : 8 ≤ B) (hH : 1 ≤ H) (hv : H ≤ B*v) (hv0 : 0 < v) :
    H^1305/B^40000 * 2^7800 ≤ v^581*H^1145/(B^18)^1726 := by
  rw [← pow_mul]
  apply paid (d:=581) hB (by positivity) _ (by decide)
  calc
    H^1305 ≤ H^1726 := pow_le_pow_right₀ hH (by decide)
    _ = H^581*H^1145 := by ring
    _ ≤ (B*v)^581*H^1145 := by gcongr
    _ = _ := by ring

theorem pay_cubic (hB : 8 ≤ B) (hH : 1 ≤ H) (hu : 1 ≤ u) (hr : 0 < r)
    (hru : H^2 ≤ r*u) :
    H^1305/B^40000 * 2^7800 ≤ r^585*u^1003*H^234/(B^5)^2825 := by
  rw [← pow_mul]
  apply paid (d:=0) hB (by positivity) _ (by decide)
  rw [pow_zero,one_mul]
  calc
    H^1305 ≤ H^1404 := pow_le_pow_right₀ hH (by decide)
    _ = ((H^2)^585 * 1) * H^234 := by ring
    _ ≤ ((r*u)^585 * u^418) * H^234 := mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ (sq_nonneg H) hru _) (one_le_pow₀ hu)
        zero_le_one (by positivity)) (by positivity)
    _ = _ := by ring

def step (c : Test) (B H : ℝ) := H / stretch c.flow B
theorem choose_test {p : RefRates} (hB : 8 ≤ B) (hH : B ≤ H)
    (hs : σ*σ = 1) (hp : Valid B p) :
    ∃ c : Test, ∃ G : ℝ, ReadyTest c p (σ*step c B H) B G ∧ H^1305/B^40000*2^7800 ≤ G := by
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
end PaperII.LFChart
end
