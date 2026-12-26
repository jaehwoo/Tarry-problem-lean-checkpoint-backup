import DBandDisplacement
import DChartData

/-! II853–868. Sum at actual displacement levels, keeping the
logarithmic count of unweighted w bands visible. In mixedSmall, the
first displacement is the product u w. In mixedR, u is unused. -/
noncomputable section
open Finset
namespace PaperII.DChart

def first (r : Row) (U : ℝ) : ℕ :=
  if 0 < r.a then index U else 0

def second (r : Row) (W : ℝ) : ℕ :=
  if 0 < r.b ∨ r = .mixedR ∨ r = .mixedSmall then index W else 0

def bandKey (r : Row) (U W : ℝ) := (r,first r U,second r W)

theorem mixed_bands (u w : ℝ) :
    bandKey .mixedR u w = (.mixedR,0,index w) ∧
    bandKey .mixedSmall (u*w) w = (.mixedSmall,index (u*w),index w) ∧
    bandKey .mixedQ u w = (.mixedQ,index u,index w) := by
  simp [bandKey,first,second,Row.a,Row.b]

variable {U W H A : ℝ}

private theorem first_le (r : Row) (hu : 0 < r.a → 1 ≤ U) :
    (U^r.a)⁻¹ ≤ geo (first r U) := by
  by_cases h : 0 < r.a
  · rw [first,if_pos h]
    exact geo_power h (hu h)
  · simp [first,Nat.eq_zero_of_not_pos h,geo]

private theorem second_le (r : Row) (hw : 0 < r.b → 1 ≤ W)
    (hcap : r = .mixedR ∨ r = .mixedSmall → W ≤ A*H) :
    (W^r.b)⁻¹ ≤ tail (index (A*H)) (second r W) := by
  by_cases h : 0 < r.b
  · rw [second,if_pos (Or.inl h),tail]
    exact (geo_power h (hw h)).trans (le_add_of_nonneg_right (by split <;> norm_num))
  · rw [second, Nat.eq_zero_of_not_pos h, pow_zero, inv_one]
    by_cases hc : r = .mixedR ∨ r = .mixedSmall
    · have hlo : index W ≤ index (A*H) := Nat.log_mono_right (Nat.floor_mono (hcap hc))
      rw [if_pos (Or.inr hc),tail,if_pos hlo]
      exact le_add_of_nonneg_left (geo_nonneg _)
    · rw [if_neg (by simp [hc])]
      simp [geo,tail]

theorem weight_le (r : Row) (hh : 1 ≤ H) (hu : 0 < r.a → 1 ≤ U)
    (hw : 0 < r.b → 1 ≤ W) (hcap : r = .mixedR ∨ r = .mixedSmall → W ≤ A*H) :
    r.weight H U W ≤ (H^38)⁻¹ * geo (first r U) * tail (index (A*H)) (second r W) := by
  have hH : 0 < H := zero_lt_one.trans_le hh
  have hl : (H^r.n)⁻¹ ≤ (H^38)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < H^38)
      (pow_le_pow_right₀ hh r.decay)
  have hU : 0 ≤ U^r.a := by
    rcases Nat.eq_zero_or_pos r.a with h|h
    · simp [h]
    exact pow_nonneg (zero_le_one.trans (hu h)) _
  have hW : 0 ≤ W^r.b := by
    rcases Nat.eq_zero_or_pos r.b with h|h
    · simp [h]
    exact pow_nonneg (zero_le_one.trans (hw h)) _
  rw [Row.weight,mul_inv,mul_inv]
  exact mul_le_mul (mul_le_mul hl (first_le r hu) (by positivity) (by positivity))
    (second_le r hw hcap) (by positivity)
    (mul_nonneg (by positivity) (geo_nonneg _))

private theorem rows : (univ : Finset Row).card = 9 := by decide

private theorem rectangle (I J : Finset ℕ) (k : ℕ) :
    ∑ z ∈ (univ : Finset Row) ×ˢ (I ×ˢ J), geo z.2.1 * tail k z.2.2 ≤
      9 * (2 * (2 + ((k:ℝ)+1))) := by
  rw [sum_product]
  change ∑ _z : Row, ∑ y ∈ I ×ˢ J, geo y.1 * tail k y.2 ≤ _
  rw [sum_const,nsmul_eq_mul,rows,Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [sum_product]
  change ∑ i ∈ I, ∑ j ∈ J, geo i * tail k j ≤ _
  simp_rw [← mul_sum]
  rw [← sum_mul]
  exact mul_le_mul (geo_sum I) (tail_sum J k)
    (sum_nonneg fun _ _ => tail_nonneg _ _) (by norm_num)

variable {ι : Type} (S : Finset ι) (r : ι → Row) (X Y cost : ι → ℝ) {M D : ℝ}

theorem band_log (hH : 1 ≤ H) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hU : ∀ i ∈ S, 0 < (r i).a → 1 ≤ X i)
    (hW : ∀ i ∈ S, 0 < (r i).b → 1 ≤ Y i)
    (hcap : ∀ i ∈ S, r i = .mixedR ∨ r i = .mixedSmall → Y i ≤ A*H)
    (hcost : ∀ i ∈ S, cost i ≤ D * (r i).weight H (X i) (Y i))
    (hcount : ∀ z : Row × ℕ × ℕ, ((S.filter fun i => bandKey (r i) (X i) (Y i) = z).card : ℝ) ≤ M) :
    (∑ i ∈ S, cost i) ≤ M * (D * (H^38)⁻¹) * (9 * (2 * (2 + ((index (A*H) : ℝ)+1)))) := by
  have hH' : 0 < H := zero_lt_one.trans_le hH
  let T := fun i => bandKey (r i) (X i) (Y i)
  let I := S.image fun i => first (r i) (X i)
  let J := S.image fun i => second (r i) (Y i)
  let B := (univ : Finset Row) ×ˢ (I ×ˢ J)
  let f := fun z : Row × ℕ × ℕ => geo z.2.1 * tail (index (A*H)) z.2.2
  have hf (z) : 0 ≤ f z := mul_nonneg (geo_nonneg _) (tail_nonneg _ _)
  have hm (i) (hi : i ∈ S) : T i ∈ B := mem_product.mpr ⟨mem_univ _,
    mem_product.mpr ⟨mem_image_of_mem _ hi,mem_image_of_mem _ hi⟩⟩
  rw [← sum_fiberwise_of_maps_to hm cost]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rectangle I J (index (A*H))) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  let L := S.filter (fun i => T i = z)
  let C := D * (H^38)⁻¹
  change ∑ i ∈ L, cost i ≤ M * C * f z
  have hc : 0 ≤ C := by unfold C; positivity
  calc
    _ ≤ ∑ _i ∈ L, C * f z := by
      refine sum_le_sum ?_
      intro i hi
      have his : i ∈ S := (mem_filter.mp hi).1
      have hiz : T i = z := (mem_filter.mp hi).2
      rw [← hiz]
      refine (hcost i his).trans ?_
      have h := weight_le (r i) hH (hU i his) (hW i his) (hcap i his)
      refine (mul_le_mul_of_nonneg_left h hD).trans_eq ?_
      change D * ((H^38)⁻¹ * geo (first (r i) (X i)) * tail (index (A*H)) (second (r i) (Y i))) =
        D * (H^38)⁻¹ * (geo (first (r i) (X i)) * tail (index (A*H)) (second (r i) (Y i)))
      simp only [mul_assoc]
    _ = (L.card:ℝ) * (C * f z) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ M * (C * f z) := mul_le_mul_of_nonneg_right (hcount z) (mul_nonneg hc (hf z))
    _ = _ := (mul_assoc _ _ _).symm

#print axioms mixed_bands
#print axioms weight_le
#print axioms band_log
end PaperII.DChart
