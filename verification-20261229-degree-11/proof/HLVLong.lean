import DBandDisplacement

/-! II1596–1601. Sum the exact dyadic length estimates starting at the
first length whose multiple by P^w reaches R. No upper cutoff is used. -/
noncomputable section
open MeasureTheory
open scoped Classical ENNReal
namespace PaperII.LVChart

private theorem length_weight {P R L : ℝ} {w n s : ℕ} (hP : 2 ≤ P) (hR : 1 ≤ R)
    (hL : 1 ≤ L) (hn : R ≤ P^w*(2:ℝ)^n) (k : ℕ) :
    P^s * ((2:ℝ)^(n+k))^(-(1139:ℝ)) * L^s ≤
      (P^(s+w*1139) * R^(-(1139:ℝ)) * L^s) * DChart.geo k := by
  have hp : 0 < P := by linarith
  have hr : 0 < R := by linarith
  have hl : 0 < L := by linarith
  have hi : (((2:ℝ)^n)^1139)⁻¹ ≤ (P^w)^1139 * (R^1139)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),inv_mul_eq_div,div_le_iff₀ (by positivity)]
    simpa only [mul_pow] using pow_le_pow_left₀ hr.le hn 1139
  have hk : (((2:ℝ)^k)^1139)⁻¹ ≤ ((2:ℝ)^k)⁻¹ :=
    inv_anti₀ (by positivity) (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide))
  rw [Real.rpow_neg (by positivity),Real.rpow_neg hr.le,
    show (1139:ℝ) = ((1139:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.rpow_natCast,
    pow_add (2:ℝ),mul_pow,mul_inv,pow_add P,pow_mul P w]
  unfold DChart.geo
  calc
    _ ≤ P^s * (((P^w)^1139 * (R^1139)⁻¹) * ((2:ℝ)^k)⁻¹) * L^s := by gcongr
    _ = _ := by ring

theorem length_union {X : Type} [MeasurableSpace X] (μ : Measure X)
    (F : ℕ → Set X) {P R L : ℝ} {w s : ℕ}
    (hP : 2 ≤ P) (hR : 1 ≤ R) (hL : 1 ≤ L)
    (ht : ∀ n : ℕ, μ (F n) ≤ ENNReal.ofReal (P^s * ((2:ℝ)^n)^(-(1139:ℝ)) * L^s))
    (E : Set X) (he : ∀ x ∈ E, ∃ n : ℕ, x ∈ F n ∧ R ≤ P^w*(2:ℝ)^n) :
    μ E ≤ ENNReal.ofReal (P^(s+w*1139+1) * R^(-(1139:ℝ)) * L^(s+w*1139+1)) := by
  have hp : 0 < P := by linarith
  have hr : 0 < R := by linarith
  have hl : 0 < L := by linarith
  have hex : ∃ n : ℕ, R ≤ P^w*(2:ℝ)^n := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt R (by norm_num : (1:ℝ) < 2)
    exact ⟨n,hn.le.trans (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by linarith)))⟩
  let n := Nat.find hex
  have hn : R ≤ P^w*(2:ℝ)^n := Nat.find_spec hex
  have hsub : E ⊆ ⋃ k : ℕ, F (n+k) := by
    intro x hx
    obtain ⟨m,hm,h⟩ := he x hx
    have hnm : n ≤ m := Nat.find_min' hex h
    exact Set.mem_iUnion.mpr ⟨m-n,by rw [Nat.add_sub_of_le hnm]; exact hm⟩
  let D := P^(s+w*1139) * R^(-(1139:ℝ)) * L^s
  have hd : 0 ≤ D := by unfold D; positivity
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun I => ?_
  have hi : (∑ k ∈ I, D * DChart.geo k) ≤ D * 2 := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (DChart.geo_sum I) hd
  have hf : D * 2 ≤ P^(s+w*1139+1) * R^(-(1139:ℝ)) * L^(s+w*1139+1) := by
    unfold D
    rw [pow_succ P]
    calc
      _ = P^(s+w*1139)*2 * R^(-(1139:ℝ)) * L^s := by ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (by positivity)) (by positivity))
        (pow_le_pow_right₀ hL (by omega)) (by positivity) (by positivity)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (hi.trans hf))
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg hd (DChart.geo_nonneg k))]
  exact Finset.sum_le_sum fun k _ => (ht (n+k)).trans (ENNReal.ofReal_le_ofReal
    (length_weight hP hR hL hn k))

#print axioms length_weight
#print axioms length_union
end PaperII.LVChart

