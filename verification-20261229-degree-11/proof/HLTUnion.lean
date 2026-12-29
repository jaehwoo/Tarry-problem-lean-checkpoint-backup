import HLTConvert
import HLTCalibrate
import HLFVolume
import HLATransport
import TNetCost

/-! II1592–1632. The box of I1574 with B₀ enlarged to H² up to
the chart loss has four-sample cost H²⁷. This common enlargement
avoids displacing an anchor or summing over the smaller sub-boxes. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperII.LRChart
open PaperII.FChart (RefRates Valid NetBounds OrderedBox ordered_net Rect signed_spacing)
namespace PaperII.LFChart

variable {B H P t W K β : ℝ}

def Realized (H K B : ℝ) (p : RefRates) (σ : ℝ) (J : CoefficientSpace 11) :=
  PathInput H K B p σ J ∧ σ*σ = 1 ∧ Valid B p

def region (H K B σ : ℝ) (c : Test) : Set (CoefficientSpace 11) :=
  {J | ∃ p G, Realized H K B p σ J ∧
    ReadyTest c p (σ*step c B H) B G ∧ H^1305/B^40000*2^7800 ≤ G}

theorem ordered_envelope (hh : 1 ≤ H) {q : ℝ} {x : Gp}
    (h : Rect H (H^2) (H^2) H W q x) :
    OrderedBox (H^3) (H^2) H W q x := by
  obtain ⟨a,b,c,d,e,f,hq⟩ := h
  have hz : H ≠ 0 := by positivity
  refine ⟨?_,hq⟩
  intro i
  fin_cases i
  · change |x 0| ≤ W*(H^3/H^2)
    rw [show H^3/H^2 = H from (div_eq_iff (pow_ne_zero 2 hz)).mpr (by ring)]
    exact a
  · change |x 1| ≤ W*(H^3/H)
    rw [show H^3/H = H^2 from (div_eq_iff hz).mpr (by ring)]
    exact b
  · rw [← pow_succ'] at c
    exact c
  · rw [mul_div_assoc] at d
    exact d
  · exact e
  · exact f

theorem region_cover (c : Test) {σ : ℝ} {n k : ℕ}
    (hP : 2 ≤ P) (hB : 8 ≤ B) (hn : B = P^n) (hh : B ≤ H)
    (hs : σ*σ = 1) (hk : B⁻¹ ≤ ((P^k)⁻¹)^2/16384)
    (ht : NetBounds P t B (100*(B^40)^3))
    (hc : ∀ (Δ : ℝ) (p : Tuple (c.cert.m-1)),
      Signed c.cert k n P Δ p → Alternative 11 P Δ β p) :
    SampleCover (c.cert.m-1) P K t β (B^40000) (H^1305) (H^9) 1 (region H K B σ c) := by
  let W := 100*(B^40)^3
  let levels := fun i : Fin (c.cert.m-1) => σ*step c B H*((i.val:ℝ)+1)
  have b := ht.scale
  have h := b.trans hh
  have h0 := zero_lt_one.trans_le h
  have hBD : B ≤ B^40 := le_self_pow₀ b (by decide)
  have hD := b.trans hBD
  have hw : B ≤ W := hBD.trans ht.width
  have hw1 := b.trans hw
  have hw3 : H^2 ≤ W*H^3 := (pow_le_pow_right₀ h (by decide : 2 ≤ 3)).trans
    (le_mul_of_one_le_left (by positivity) hw1)
  have hw2 : H ≤ W*H^2 := (le_self_pow₀ h (by decide : 2 ≠ 0)).trans
    (le_mul_of_one_le_left (by positivity) hw1)
  obtain ⟨N,net,hN,hnet,_,hrnd⟩ := ordered_net h hw1 hw3 hw2 levels
  refine ⟨by positivity,by positivity,zero_le_one,{0},N,fun _ => net,?_,?_,fun _ => hnet,?_⟩
  · simpa only [Finset.card_singleton,Nat.cast_one,mul_one] using one_le_pow₀ (n:=40000) b
  · have ho : 0 ≤ FChart.orderedCost W := by
      unfold FChart.orderedCost FChart.orderedFactor FChart.prodCost
      positivity
    have hm : FChart.orderedCost W ≤ B^40000 :=
      ((le_mul_of_one_le_right ho (one_le_pow₀ (n:=2) (one_le_pow₀ (n:=29) b))).trans ht.ordered).trans
        (pow_le_pow_right₀ b (by decide : 20000 ≤ 40000))
    rw [show (H^3)^3 * H^2 / H^2 = H^9 by rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 h0.ne'),← pow_mul]] at hN
    exact hN.trans (mul_le_mul_of_nonneg_right hm (by positivity))
  rintro J ⟨p,G,⟨hp,_,ha,hχ,hd,_⟩,htest,hpay⟩
  have h2 : 2*B ≤ B^40 := calc
    _ ≤ B*B := by gcongr; linarith
    _ = B^2 := by ring
    _ ≤ _ := pow_le_pow_right₀ b (by decide)
  have bound (a : ℝ) (ha : |a| ≤ B) (z : ℝ) (hz : 0 < z) :
      2*(z*|a|) ≤ B^40*z := by
    rw [mul_left_comm 2, mul_comm (B^40)]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2)).trans h2) hz.le
  have hr : 2*p.r H ≤ B^40*H := bound _ ha H h0
  have hv : 2*p.v H ≤ B^40*H^2 := (bound _ hχ H h0).trans
    (mul_le_mul_of_nonneg_left (le_self_pow₀ h (by decide)) (by positivity))
  have hu : 2*p.u H ≤ B^40*H^2 := bound _ hd _ (by positivity)
  have hcap : H*H^2 ≤ B^40*H*H^2 := by
    rw [mul_assoc (B^40)]
    exact le_mul_of_one_le_left (by positivity) hD
  obtain ⟨_,hs',hroom,hst,_⟩ := signed_spacing c.flow hB hh hs
  obtain ⟨l,x,hwin,hcomp,hl,hx,hy⟩ := convert_path c k n hp hP b hn.le hk
    hs' hroom hst h0 htest hpay h0 (sq_pos_of_pos h0) (sq_pos_of_pos h0) hD hBD hcap hr hv hu
  have hf := hrnd l (hl.trans hw) x (hx.trans hw) (by
    intro i
    obtain ⟨z,y,hz,hy',he⟩ := hy i
    exact ⟨z,y,ordered_envelope h hz,hy'.trans hw,he⟩)
  refine ⟨0,Finset.mem_singleton_self _,x,hwin,⟨hf.1.trans ht.ordRad,?_⟩,hc _ _ hcomp⟩
  intro i
  obtain ⟨g,hg,u,hu,hb⟩ := hf.2 i
  exact ⟨g,hg,u,hu,hb.trans ht.ordRad⟩

#print axioms ordered_envelope
#print axioms region_cover
end PaperII.LFChart
end

/-! II1592–1632. One union over the three four-node comparisons and the
two possible signs. All frame box and sampling constants are uniform
over the original label, the section and the dyadic level. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperII.LRChart MeasureTheory
open PaperII.FChart (net_bounds Valid)
open scoped Classical ENNReal
namespace PaperII.LFChart

theorem choose_exponents (k : Model → ℕ) (n₀ : ℕ) :
    ∃ n : ℕ, n₀ ≤ n ∧ ∀ P : ℝ, 2 ≤ P → 8 ≤ P^n ∧
      ∀ c, (P^n)⁻¹ ≤ ((P^(k c))⁻¹)^2/16384 := by
  let m := Finset.univ.sup k
  let n := max n₀ (m*2+14)
  have hn : m*2+14 ≤ n := le_max_right _ _
  refine ⟨n,le_max_left _ _,?_⟩
  intro P hP
  have h1 : 1 ≤ P := by linarith
  constructor
  · calc
      (8:ℝ) = 2^3 := by norm_num
      _ ≤ P^3 := pow_le_pow_left₀ (by norm_num) hP _
      _ ≤ P^n := pow_le_pow_right₀ h1 (by omega)
  intro c
  have hk : k c ≤ m := Finset.le_sup (f:=k) (Finset.mem_univ c)
  have h : (P^(k c))^2*16384 ≤ P^n := by
    calc
      _ ≤ (P^(k c))^2*P^14 := mul_le_mul_of_nonneg_left
        ((by norm_num : (16384:ℝ) ≤ 2^14).trans (pow_le_pow_left₀ (by norm_num) hP _))
        (sq_nonneg _)
      _ ≤ P^n := by
        rw [← pow_mul,← pow_add]
        exact pow_le_pow_right₀ h1 (by omega)
  rw [inv_pow,div_eq_mul_inv,← mul_inv]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr h

theorem absorb_tz (E : ℝ) (n : ℕ) :
    ∃ s : ℕ, ∀ P : ℝ, 2 ≤ P → 6 * (P^E*((P^n)^40000)^6) ≤ P^s := by
  obtain ⟨e,he⟩ := exists_nat_ge E
  refine ⟨3 + (e + n*40000*6),?_⟩
  intro P hP
  have h1 : 1 ≤ P := by linarith
  have hE : P^E ≤ P^e := (Real.rpow_le_rpow_of_exponent_le h1 he).trans_eq
    (Real.rpow_natCast P e)
  have hc : (6:ℝ) ≤ P^3 :=
    (by norm_num : (6:ℝ) ≤ 2^3).trans (pow_le_pow_left₀ (by norm_num) hP _)
  rw [pow_add,pow_add,pow_mul P (n*40000),pow_mul P n 40000]
  gcongr

/-- The full H^2 envelope leaves 139 spare powers of H in degree 11. -/
theorem box_price {H : ℝ} (h : 1 ≤ H) :
    (H^1305)⁻¹ * (H^9)^3 * 1 ≤ H^(-(1139:ℝ)) := by
  have hh := zero_lt_one.trans_le h
  rw [Real.rpow_neg hh.le, show (1139:ℝ) = ((1139:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  calc
    _ = (H^1278)⁻¹ := by field_simp; ring
    _ ≤ _ := inv_anti₀ (pow_pos hh 1139) (pow_le_pow_right₀ h (by decide : 1139 ≤ 1278))

def orient (b : Bool) : ℝ := if b then 1 else -1

theorem orient_sq (b : Bool) : orient b * orient b = 1 := by cases b <;> norm_num [orient]

theorem realized_bound_of_margins (hTable : PaperII.LRChart.CorrectTable) (hm : ∃ k : Model → ℕ, ∀ c, Margin c (k c)) (f n₀ : ℕ) :
    ∃ n s : ℕ, n₀ ≤ n ∧ ∀ {P H : ℝ} {Y : Set (CoefficientSpace 11)},
      2 ≤ P → P^n ≤ H → (∀ J ∈ Y, ∃ p σ, Realized H (P^f) (P^n) p σ J) →
      coefficientMeasure 11 Y ≤ ENNReal.ofReal (P^s * H^(-(1139:ℝ))) := by
  obtain ⟨k,hk⟩ := hm
  obtain ⟨n,hn,hn'⟩ := choose_exponents k n₀
  obtain ⟨t,ht⟩ := net_bounds n
  obtain ⟨β,hβ⟩ := LAChart.signed_transport hTable n
  obtain ⟨E,_,he⟩ := common_law f t β
  obtain ⟨s,hs⟩ := absorb_tz E n
  refine ⟨n,s,hn,?_⟩
  intro P H Y hP hH hY
  obtain ⟨hB,hk'⟩ := hn' P hP
  have hb : 1 ≤ P^n := by linarith
  have hK : (P^f : ℝ) ≤ P^(f:ℝ) := by rw [Real.rpow_natCast]
  let piece := fun i : Test × Bool => region H (P^f) (P^n) (orient i.2) i.1
  have hsub : Y ⊆ ⋃ i ∈ (Finset.univ : Finset (Test × Bool)), piece i := by
    intro J hJ
    obtain ⟨p,σ,hz⟩ := hY J hJ
    obtain ⟨c,G,htest,hgain⟩ := choose_test hB hH hz.2.1 hz.2.2
    have ho : ∃ b, orient b = σ := by
      have heq := hz.2.1
      rw [← sq] at heq
      rcases sq_eq_one_iff.mp heq with h|h
      · exact ⟨true,h.symm⟩
      · exact ⟨false,h.symm⟩
    obtain ⟨b,rfl⟩ := ho
    exact Set.mem_iUnion₂.mpr ⟨(c,b),Finset.mem_univ _,p,G,hz,htest,hgain⟩
  have ht' (i : Test × Bool) : coefficientMeasure 11 (piece i) ≤
      ENNReal.ofReal ((P^E*((P^n)^40000)^6) * H^(-(1139:ℝ))) := by
    have hr : i.1.cert.m-1 = 3 := by rw [test_length]
    have hc := region_cover (K:=P^f) (β:=(β:ℝ)) (n:=n) (k:=k i.1.cert) i.1 hP hB rfl hH (orient_sq i.2) (hk' i.1.cert) (ht hB rfl)
      (fun Δ p h => hβ P β hP le_rfl i.1.cert _ Δ p (hk i.1.cert) h)
    have hv := sample_volume (by omega : i.1.cert.m-1 ≤ 4)
      (he _ (Or.inr hr)) hP (by positivity) hK (one_le_pow₀ hb) hc
    rw [hr] at hv
    apply hv.trans
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left (box_price (hb.trans hH)) (by positivity)
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => ht' i)).trans ?_
  have hc : (Finset.univ : Finset (Test × Bool)).card = 6 := by decide
  rw [Finset.sum_const,hc,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_assoc]
  norm_num only [Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (hs P hP) (Real.rpow_nonneg (zero_le_one.trans (hb.trans hH)) _)

#print axioms choose_exponents
#print axioms absorb_tz
#print axioms box_price
#print axioms orient_sq
#print axioms realized_bound_of_margins
end PaperII.LFChart
end
