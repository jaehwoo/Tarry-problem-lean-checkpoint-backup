import RateSixData
noncomputable section
open scoped ENNReal Classical
open PaperI MeasureTheory Finset
namespace PaperII.RateSix

theorem geometric {z : ℝ} (hz : 0 < z) :
    Summable (factor (-z)) ∧ ∑' n, factor (-z) n = geo z := by
  have he : factor (-z) = fun n : ℕ => ((2:ℝ)^(-z))^n := by
    funext n
    unfold factor
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), mul_comm,
      Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  rw [he]
  have ha := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ)<2) (neg_neg_of_pos hz)
  exact ⟨summable_geometric_of_lt_one (by positivity) ha,
    tsum_geometric_of_lt_one (by positivity) ha⟩

theorem inverse {M p η : ℝ} (hp : 1 < p) (hη : 0 < η) (hM : 0 ≤ M)
    (I : Finset ℕ) (r n : ℕ → ℕ)
    (hc : ∀ z, ((I.filter (fun i => r i = z)).card : ℝ) ≤ M) :
    ∑ i ∈ I, gain p η (r i) (n i) ≤ M * geo (1/(2*(p-1))) := by
  let z := 1/(2*(p-1))
  have hz : 0 < z := by
    have : 0 < p-1 := by linarith
    unfold z
    positivity
  have ha (i : ℕ) : factor (-η) (n i) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (by linarith)
  have h := geometric hz
  rw [← sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem r hi :
    ∀ i ∈ I, r i ∈ I.image r)]
  calc
    _ ≤ ∑ t ∈ I.image r, M * factor (-z) t := by
      refine sum_le_sum fun t _ => ?_
      calc
        _ ≤ ∑ _i ∈ I.filter (fun i => r i = t), factor (-z) t := by
          refine sum_le_sum fun i hi => ?_
          unfold gain
          rw [(mem_filter.mp hi).2]
          exact mul_le_of_le_one_right (factor_pos _ _).le (ha i)
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hc t) (factor_pos _ _).le
    _ ≤ _ := by
      rw [← mul_sum,← h.2]
      exact mul_le_mul_of_nonneg_left (h.1.sum_le_tsum _ (fun i _ => (factor_pos _ i).le)) hM

theorem gain_identity {p η D : ℝ} (hp : 1 < p) (hD : 0 ≤ D) (r n : ℕ) :
    (gain p η r n)^(1-p)*(D*(2:ℝ)^n)^(p-1) =
      D^(p-1) * charge ((1+η)*(p-1)) r n := by
  unfold gain charge
  rw [Real.mul_rpow (factor_pos _ _).le (factor_pos _ _).le,
      Real.mul_rpow hD (by positivity)]
  unfold factor
  rw [← Real.rpow_mul (by positivity : 0 ≤ (2:ℝ)^r),
      ← Real.rpow_mul (by positivity : 0 ≤ (2:ℝ)^n)]
  have h : -(1/(2*(p-1))) * (1-p) = 1/2 := by
    have : p-1 ≠ 0 := by linarith
    field_simp
    ring
  rw [h,show (1+η)*(p-1) = -η*(1-p)+(p-1) by ring,
    Real.rpow_add (by positivity : 0 < (2:ℝ)^n)]
  ring

theorem pointwise {κ : Type} {M D p η : ℝ} (s : Finset κ)
    (a : κ → ℕ) (r n : ℕ → ℕ) (x : κ → ℝ)
    (hp : 1 < p) (hη : 0 < η) (hM : 0 ≤ M) (hD : 0 ≤ D) (hx : ∀ j, 0 ≤ x j)
    (hc : ∀ z, (((s.image a).filter (fun i => r i = z)).card : ℝ) ≤ M)
    (hpack : ∀ i ∈ s.image a, ((s.filter (fun j => a j = i)).card : ℝ) ≤ D * (2:ℝ)^(n i)) :
    (∑ j ∈ s, x j)^p ≤
      (geo (1/(2*(p-1))))^(p-1)*(M*D)^(p-1) *
        ∑ j ∈ s, (x j)^p * charge ((1+η)*(p-1)) (r (a j)) (n (a j)) := by
  let L := fun i => s.filter (fun j => a j = i)
  let I := s.image a
  let A := fun i => ∑ j ∈ L i, x j
  let w := fun i => gain p η (r i) (n i)
  have hm : ∀ j ∈ s, a j ∈ I := fun j hj => mem_image_of_mem a hj
  have hA (i) : 0 ≤ A i := sum_nonneg (fun j _ => hx j)
  have hw (i) : 0 < w i := mul_pos (factor_pos _ _) (factor_pos _ _)
  have hg := weightedSumRpow I A w hp (fun i _ => hA i) (fun i _ => hw i)
  rw [← sum_fiberwise_of_maps_to hm x, ← sum_fiberwise_of_maps_to hm
    (fun j => (x j)^p * charge ((1+η)*(p-1)) (r (a j)) (n (a j)))]
  apply le_trans hg
  let G := geo (1/(2*(p-1)))
  have hQ : ∑ i ∈ I, w i ≤ M*G := inverse hp hη hM I r n hc
  have hQ₀ : 0 ≤ ∑ i ∈ I, w i := sum_nonneg (fun i _ => (hw i).le)
  have hG : 0 < G := by
    have : 0 < p-1 := by linarith
    exact geo_pos (by positivity)
  have hp' : 0 ≤ p-1 := by linarith
  have hfact : G^(p-1)*(M*D)^(p-1) = (M*G)^(p-1)*D^(p-1) := by
    rw [Real.mul_rpow hM hD, Real.mul_rpow hM hG.le]
    ring
  rw [hfact,mul_assoc]
  refine mul_le_mul (Real.rpow_le_rpow hQ₀ hQ hp') ?_
    (sum_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (hw i).le _)
      (Real.rpow_nonneg (hA i) _)) (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (L i) hp.le (fun j _ => hx j)
  have h' := h.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (hpack i hi) hp')
    (sum_nonneg (fun j _ => Real.rpow_nonneg (hx j) _)))
  apply le_trans (mul_le_mul_of_nonneg_left h' (Real.rpow_nonneg (hw i).le (1-p)))
  rw [← mul_assoc,gain_identity hp hD,mul_assoc]
  apply le_of_eq
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [(mem_filter.mp hj).2,mul_comm]

#print axioms geometric
#print axioms inverse
#print axioms gain_identity
#print axioms pointwise
end PaperII.RateSix
