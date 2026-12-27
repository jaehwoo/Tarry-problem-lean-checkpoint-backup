import VBandDisplacement
import VChartData

/-! II1152. Sum over the actual displacement bands. In mixedSmall, the
first displacement is the product u w. In mixedR, u is unused. -/
noncomputable section
open Finset
namespace PaperII.VChart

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
  · simp [first,Nat.eq_zero_of_not_pos h,geo,DChart.geo]

private theorem outer_le (r : Row) (hh : 1 ≤ H) (ha : 1 ≤ A) (hw : 1 ≤ W)
    (hcap : r = .mixedR ∨ r = .mixedSmall → W ≤ A*H)
    (htm : r = .terminalQ → H ≤ A*W) :
    W^r.extra / (H^r.n * W^r.b) ≤ A^7 * (H^89)⁻¹ * tail (index (A*H)) (second r W) := by
  have hH : 0 < H := zero_lt_one.trans_le hh
  have hA : 0 < A := zero_lt_one.trans_le ha
  have hW : 0 < W := zero_lt_one.trans_le hw
  by_cases ht : r = .terminalQ
  · subst r
    have hs := pow_le_pow_left₀ hH.le (htm rfl) 7
    have hg := (geo_power (show 0 < 33 by decide) hw).trans (down (index (A*H)) _)
    simp only [Row.extra,Row.n,Row.b,second,if_pos (show 0 < (40:ℕ) ∨
      Row.terminalQ = .mixedR ∨ Row.terminalQ = .mixedSmall from Or.inl (by decide)),pow_zero]
    calc
      _ = H^7 * (H^89)⁻¹ * (W^40)⁻¹ := by field_simp; ring
      _ ≤ (A*W)^7 * (H^89)⁻¹ * (W^40)⁻¹ := by gcongr
      _ = A^7 * (H^89)⁻¹ * (W^33)⁻¹ := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hg (by positivity)
  by_cases hm : r = .mixedSmall
  · subst r
    have hs := reverse_seventh hw (hcap (.inr rfl))
    simp [Row.extra,Row.n,Row.b,second]
    calc
      _ ≤ ((A*H)^7 * tail (index (A*H)) (index W)) / H^96 := by gcongr
      _ = _ := by field_simp; ring
  have h0 : r.extra = 0 := by cases r <;> first | rfl | contradiction
  have hl : (H^r.n)⁻¹ ≤ A^7 * (H^89)⁻¹ := by
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ ha))
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < H^89)
      (pow_le_pow_right₀ hh (r.decay ht))
  have hu : (W^r.b)⁻¹ ≤ geo (second r W) := by
    by_cases h : 0 < r.b
    · rw [second,if_pos (Or.inl h)]
      exact geo_power h hw
    · have hn : r ≠ .mixedR := by rintro rfl; exact h (by decide)
      simp [second,h,hn,hm,Nat.eq_zero_of_not_pos h,geo,DChart.geo]
  rw [h0,pow_zero,one_div,mul_inv]
  exact mul_le_mul hl (hu.trans (down _ _)) (by positivity) (by positivity)

theorem weight_le (r : Row) (hh : 1 ≤ H) (ha : 1 ≤ A) (hu : 1 ≤ U) (hw : 1 ≤ W)
    (hcap : r = .mixedR ∨ r = .mixedSmall → W ≤ A*H)
    (htm : r = .terminalQ → H ≤ A*W) :
    r.weight H U W ≤ (A^7 * (H^89)⁻¹) * geo (first r U) * tail (index (A*H)) (second r W) := by
  have hH : 0 < H := zero_lt_one.trans_le hh
  have hU : 0 < U := zero_lt_one.trans_le hu
  have hW : 0 < W := zero_lt_one.trans_le hw
  calc
    _ = (U^r.a)⁻¹ * (W^r.extra / (H^r.n * W^r.b)) := by
      simp only [Row.weight,div_eq_mul_inv,mul_inv]; ring
    _ ≤ geo (first r U) * (A^7 * (H^89)⁻¹ * tail (index (A*H)) (second r W)) :=
      mul_le_mul (first_le r (fun _ => hu)) (outer_le r hh ha hw hcap htm)
        (by positivity) (geo_nonneg _)
    _ = _ := by ring

private theorem rows : (univ : Finset Row).card = 9 := by decide

private theorem rectangle (I J : Finset ℕ) (k : ℕ) :
    ∑ z ∈ (univ : Finset Row) ×ˢ (I ×ˢ J), geo z.2.1 * tail k z.2.2 ≤
      9 * (2 * 6) := by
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

theorem band_sum (ha : 1 ≤ A) (hH : 1 ≤ H) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hU : ∀ i ∈ S, 1 ≤ X i)
    (hW : ∀ i ∈ S, 1 ≤ Y i)
    (hcap : ∀ i ∈ S, r i = .mixedR ∨ r i = .mixedSmall → Y i ≤ A*H)
    (htm : ∀ i ∈ S, r i = .terminalQ → H ≤ A*Y i)
    (hcost : ∀ i ∈ S, cost i ≤ D * (r i).weight H (X i) (Y i))
    (hcount : ∀ z : Row × ℕ × ℕ, ((S.filter fun i => bandKey (r i) (X i) (Y i) = z).card : ℝ) ≤ M) :
    (∑ i ∈ S, cost i) ≤ M * (D * (A^7 * (H^89)⁻¹)) * (9 * (2 * 6)) := by
  have hA' : 0 < A := zero_lt_one.trans_le ha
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
  let C := D * (A^7 * (H^89)⁻¹)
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
      have h := weight_le (r i) hH ha (hU i his) (hW i his) (hcap i his) (htm i his)
      refine (mul_le_mul_of_nonneg_left h hD).trans_eq ?_
      change D * ((A^7 * (H^89)⁻¹) * geo (first (r i) (X i)) * tail (index (A*H)) (second (r i) (Y i))) =
        D * (A^7 * (H^89)⁻¹) * (geo (first (r i) (X i)) * tail (index (A*H)) (second (r i) (Y i)))
      simp only [mul_assoc]
    _ = (L.card:ℝ) * (C * f z) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ M * (C * f z) := mul_le_mul_of_nonneg_right (hcount z) (mul_nonneg hc (hf z))
    _ = _ := (mul_assoc _ _ _).symm

#print axioms mixed_bands
#print axioms weight_le
#print axioms band_sum
#print axioms rectangle
#print axioms rows
#print axioms outer_le
#print axioms first_le
end PaperII.VChart

