import SXTBox

/-! II1362–1366. One union over the three four-node comparisons and the
two possible signs. All frame box and sampling constants are uniform
over the original label, the section and the dyadic level. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperII.SRChart MeasureTheory
open PaperII.FChart (net_bounds Valid)
open scoped Classical ENNReal
namespace PaperII.SFChart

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
    ∃ s : ℕ, ∀ P : ℝ, 2 ≤ P → 6 * (P^E*((P^n)^20000)^6) ≤ P^s := by
  obtain ⟨e,he⟩ := exists_nat_ge E
  refine ⟨3 + (e + n*20000*6),?_⟩
  intro P hP
  have h1 : 1 ≤ P := by linarith
  have hE : P^E ≤ P^e := (Real.rpow_le_rpow_of_exponent_le h1 he).trans_eq
    (Real.rpow_natCast P e)
  have hc : (6:ℝ) ≤ P^3 :=
    (by norm_num : (6:ℝ) ≤ 2^3).trans (pow_le_pow_left₀ (by norm_num) hP _)
  rw [pow_add,pow_add,pow_mul P (n*20000),pow_mul P n 20000]
  gcongr

theorem box_price {H : ℝ} (h : 0 < H) :
    (H^175)⁻¹ * (H^9)^3 * 1 = H^(-(148:ℝ)) := by
  rw [Real.rpow_neg h.le, show (148:ℝ) = ((148:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  field_simp
  ring

def orient (b : Bool) : ℝ := if b then 1 else -1

theorem orient_sq (b : Bool) : orient b * orient b = 1 := by cases b <;> norm_num [orient]

theorem realized_bound_of_margins (hm : ∃ k : Model → ℕ, ∀ c, Margin c (k c)) (f n₀ : ℕ) :
    ∃ n s : ℕ, n₀ ≤ n ∧ ∀ {P H : ℝ} {Y : Set (CoefficientSpace 6)},
      2 ≤ P → P^n ≤ H → (∀ J ∈ Y, ∃ p σ, Realized H (P^f) (P^n) p σ J) →
      coefficientMeasure 6 Y ≤ ENNReal.ofReal (P^s * H^(-(148:ℝ))) := by
  obtain ⟨k,hk⟩ := hm
  obtain ⟨n,hn,hn'⟩ := choose_exponents k n₀
  obtain ⟨t,ht⟩ := net_bounds n
  obtain ⟨β,hβ⟩ := SAChart.signed_transport n
  obtain ⟨E,_,he⟩ := common_law f t β
  obtain ⟨s,hs⟩ := absorb_tz E n
  refine ⟨n,s,hn,?_⟩
  intro P H Y hP hH hY
  obtain ⟨hB,hk'⟩ := hn' P hP
  have hb : 1 ≤ P^n := by linarith
  have h0 := zero_lt_one.trans_le (hb.trans hH)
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
  have ht' (i : Test × Bool) : coefficientMeasure 6 (piece i) ≤
      ENNReal.ofReal ((P^E*((P^n)^20000)^6) * H^(-(148:ℝ))) := by
    have hr : i.1.cert.m-1 = 3 := by rw [test_length]
    have hc := region_cover (K:=P^f) (β:=(β:ℝ)) (n:=n) (k:=k i.1.cert) i.1 hP hB rfl hH (orient_sq i.2) (hk' i.1.cert) (ht hB rfl)
      (fun Δ p h => hβ P β hP le_rfl i.1.cert _ Δ p (hk i.1.cert) h)
    have hv := sample_volume (by omega : i.1.cert.m-1 ≤ 4)
      (he _ (Or.inr hr)) hP (by positivity) hK (one_le_pow₀ hb) hc
    rw [hr,box_price h0] at hv
    exact hv
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => ht' i)).trans ?_
  have hc : (Finset.univ : Finset (Test × Bool)).card = 6 := by decide
  rw [Finset.sum_const,hc,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_assoc]
  norm_num only [Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (hs P hP) (by positivity)

#print axioms choose_exponents
#print axioms absorb_tz
#print axioms box_price
#print axioms orient_sq
#print axioms realized_bound_of_margins
end PaperII.SFChart
