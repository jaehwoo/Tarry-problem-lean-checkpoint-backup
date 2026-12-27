import AMajorant
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis prodCost orderedFactor orderedRadius)
open scoped Classical ENNReal
namespace PaperII.AChart

open PaperII.DChart (index geo geo_nonneg geo_power geo_sum)
open Finset

private theorem pair_sum (I J : Finset ℕ) :
    ∑ z ∈ I ×ˢ J, geo z.1 * geo z.2 ≤ 4 := by
  rw [sum_product]
  change ∑ i ∈ I, ∑ j ∈ J, geo i * geo j ≤ _
  simp_rw [← mul_sum]
  rw [← sum_mul]
  exact (mul_le_mul (geo_sum I) (geo_sum J) (sum_nonneg fun _ _ => geo_nonneg _)
    (by norm_num)).trans_eq (by norm_num)

theorem weight_sum {ι : Type} {H B D : ℝ} (S : Finset ι) (large : ι → Bool)
    (U W cost : ι → ℝ) (hH : 1 ≤ H) (hB : 1 ≤ B) (hD : 0 ≤ D)
    (hu : ∀ i ∈ S, 1 ≤ U i) (hw : ∀ i ∈ S, 1 ≤ W i)
    (hr : ∀ i ∈ S, if large i then H ≤ U i * W i else U i * W i ≤ B*H)
    (hc : ∀ i ∈ S, cost i ≤ D * Weight H (U i) (W i) (large i))
    (hm : ∀ z : ℕ × ℕ, ((S.filter fun i => (index (U i), index (W i)) = z).card : ℝ) ≤ 4) :
    ∑ i ∈ S, cost i ≤ 16 * D * B^13 * H^(-(38:ℝ)) := by
  have hh := zero_lt_one.trans_le hH
  let T := fun i => (index (U i),index (W i))
  let I := S.image fun i => index (U i)
  let J := S.image fun i => index (W i)
  let g := fun z : ℕ × ℕ => geo z.1 * geo z.2
  let R := D*(B^13*(H^45)⁻¹)
  have hr0 : 0 ≤ R := by unfold R; positivity
  have hmap (i) (hi : i ∈ S) : T i ∈ I ×ˢ J :=
    mem_product.mpr ⟨mem_image_of_mem _ hi,mem_image_of_mem _ hi⟩
  have hd : (H^45)⁻¹ ≤ H^(-(38:ℝ)) := by
    rw [← Real.rpow_natCast H 45,← Real.rpow_neg hh.le]
    exact Real.rpow_le_rpow_of_exponent_le hH (by norm_num)
  rw [← sum_fiberwise_of_maps_to hmap cost]
  refine le_trans ?_ (show 4*R*4 ≤ 16*D*B^13*H^(-(38:ℝ)) by
    have h := mul_le_mul_of_nonneg_left hd (show 0 ≤ 16*D*B^13 by positivity)
    unfold R
    linarith only [h])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pair_sum I J) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  let L := S.filter (fun i => T i = z)
  have hg : 0 ≤ g z := mul_nonneg (geo_nonneg _) (geo_nonneg _)
  change ∑ i ∈ L, cost i ≤ 4 * R * g z
  calc
    _ ≤ ∑ _i ∈ L, R * g z := by
      refine sum_le_sum ?_
      intro i hi
      have his : i ∈ S := (mem_filter.mp hi).1
      have hiz : T i = z := (mem_filter.mp hi).2
      rw [← hiz]
      have hp := (hc i his).trans (mul_le_mul_of_nonneg_left
        (sum_majorant hH hB (hu i his) (hw i his) (hr i his)) hD)
      have hu' : (U i)⁻¹ ≤ geo (index (U i)) := by
        simpa only [pow_one] using geo_power (by decide : 0 < 1) (hu i his)
      have hw' : (W i)⁻¹ ≤ geo (index (W i)) := by
        simpa only [pow_one] using geo_power (by decide : 0 < 1) (hw i his)
      have hw0 := zero_lt_one.trans_le (hw i his)
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul hu' hw' (by positivity) (geo_nonneg _)) hr0
      exact hp.trans ((show D * (B^13 * (H^45)⁻¹ * (U i)⁻¹ * (W i)⁻¹) =
        R * ((U i)⁻¹*(W i)⁻¹) by unfold R; ring).le.trans hmul)
    _ = (L.card:ℝ) * (R * g z) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ 4 * (R * g z) := mul_le_mul_of_nonneg_right (hm z) (mul_nonneg hr0 hg)
    _ = _ := (mul_assoc _ _ _).symm

#print axioms pair_sum
#print axioms weight_sum
end PaperII.AChart
