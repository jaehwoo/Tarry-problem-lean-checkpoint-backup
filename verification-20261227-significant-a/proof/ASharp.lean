import AParabSum
import ACubicSum
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis prodCost orderedFactor orderedRadius)
open scoped Classical ENNReal
namespace PaperII.AChart

open Finset
open PaperII.FChart (dyad)
open PaperII.DChart (index geo geo_sum)

variable {ι : Type} {H B D : ℝ}

private theorem sum_slices (S : Finset ι) (x cost : ι → ℝ) (k : ℕ) (hk : 0 < k)
    (hD : 0 ≤ D)
    (hc : ∀ n, ∑ i ∈ S.filter (fun i => index (x i) = n), cost i ≤ D * (dyad n ^ k)⁻¹) :
    ∑ i ∈ S, cost i ≤ D*2 := by
  let f := fun i => index (x i)
  let I := S.image f
  rw [← sum_fiberwise_of_maps_to (t:=I) (g:=f) (fun _ h => mem_image_of_mem f h) cost]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (geo_sum I) hD)
  rw [mul_sum]
  apply sum_le_sum
  intro n _
  have hd : 1 ≤ dyad n := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  exact (hc n).trans (mul_le_mul_of_nonneg_left
    (inv_anti₀ (zero_lt_one.trans_le hd) (le_self_pow₀ hd hk.ne')) hD)

theorem parab_sharp (S : Finset ι) (U W cost : ι → ℝ)
    (hH : 1 ≤ H) (hB : 1 ≤ B) (hD : 0 ≤ D)
    (hu : ∀ i ∈ S, 1 ≤ U i) (hw : ∀ i ∈ S, 1 ≤ W i)
    (hr : ∀ i ∈ S, U i * W i ≤ B*H)
    (hc : ∀ i ∈ S, cost i ≤ D * Weight H (U i) (W i) false)
    (hm : ∀ z : ℕ × ℕ, ((S.filter fun i => (index (U i), index (W i)) = z).card : ℝ) ≤ 4) :
    ∑ i ∈ S, cost i ≤ 256 * D * B^12 * (H^48)⁻¹ := by
  refine (sum_slices S W cost 3 (by decide) (by positivity : 0 ≤ 128 * D * B^12 * (H^48)⁻¹)
    (parab_slice S U W cost hH hB hD hu hw hr hc hm)).trans_eq ?_
  ring

theorem cubic_sharp (S : Finset ι) (U W cost : ι → ℝ)
    (hH : 1 ≤ H) (hD : 0 ≤ D)
    (hu : ∀ i ∈ S, 1 ≤ U i) (hw : ∀ i ∈ S, 1 ≤ W i)
    (hr : ∀ i ∈ S, H ≤ U i * W i)
    (hc : ∀ i ∈ S, cost i ≤ D * Weight H (U i) (W i) true)
    (hm : ∀ z : ℕ × ℕ, ((S.filter fun i => (index (U i), index (W i)) = z).card : ℝ) ≤ 4) :
    ∑ i ∈ S, cost i ≤ 40 * 2^21 * D * (H^46)⁻¹ := by
  refine (sum_slices S U cost 14 (by decide) (by positivity : 0 ≤ 20 * 2^21 * D * (H^46)⁻¹)
    (cubic_slice S U W cost hH hD hu hw hr hc hm)).trans_eq ?_
  ring

#print axioms sum_slices
#print axioms parab_sharp
#print axioms cubic_sharp
end PaperII.AChart
