import AMajorant
import FTerminal

/-! II961 and II973. Retain the full decay by summing in U at
fixed W for the parabolic range, and in W at fixed U for the cubic range. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis prodCost orderedFactor orderedRadius)
open scoped Classical ENNReal
namespace PaperII.AChart

open PaperII.DChart (index geo geo_nonneg geo_sum)
open PaperII.FChart (dyad dyad_pos dyad_bounds sum_up_power sum_down_power)
open Finset

variable {ι : Type} {H B D : ℝ}

theorem cubic_slice (S : Finset ι) (U W cost : ι → ℝ)
    (hH : 1 ≤ H) (hD : 0 ≤ D)
    (hu : ∀ i ∈ S, 1 ≤ U i) (hw : ∀ i ∈ S, 1 ≤ W i)
    (hr : ∀ i ∈ S, H ≤ U i * W i)
    (hc : ∀ i ∈ S, cost i ≤ D * Weight H (U i) (W i) true)
    (hm : ∀ z : ℕ × ℕ, ((S.filter fun i => (index (U i), index (W i)) = z).card : ℝ) ≤ 4)
    (n : ℕ) :
    ∑ i ∈ S.filter (fun i => index (U i) = n), cost i ≤
      20 * 2^21 * D * (H^46)⁻¹ * (dyad n ^ 14)⁻¹ := by
  let L := dyad n
  have hl : 0 < L := dyad_pos n
  let s := S.filter (fun i => index (U i) = n)
  have hi (i) (h : i ∈ s) : i ∈ S := (mem_filter.mp h).1
  have hs (i) (h : i ∈ s) : L ≤ U i ∧ U i ≤ 2*L := by
    have he : index (U i) = n := (mem_filter.mp h).2
    unfold L
    rw [← he]
    exact dyad_bounds (hu i (hi i h))
  have hx (i) (h : i ∈ s) : H/(2*L) ≤ W i :=
    (div_le_iff₀' (by positivity)).mpr ((hr i (hi i h)).trans (mul_le_mul_of_nonneg_right
      (hs i h).2 (zero_le_one.trans (hw i (hi i h)))))
  have hcnt (z : ℕ) : ((s.filter fun i => index (W i) = z).card : ℝ) ≤ 4 := by
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hm (n,z))
    intro i h
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hi i ha, Prod.ext (mem_filter.mp ha).2 hb⟩
  let C := D * ((H^25)⁻¹ * (L^35)⁻¹)
  have hh := zero_lt_one.trans_le hH
  have hcost (i) (h : i ∈ s) : cost i ≤ C * (W i ^ 21)⁻¹ := by
    have hu0 := zero_lt_one.trans_le (hu i (hi i h))
    have hw0 := zero_lt_one.trans_le (hw i (hi i h))
    refine (hc i (hi i h)).trans ?_
    rw [(prices hh hu0 hw0).2 (hr i (hi i h))]
    have hu' := inv_anti₀ (pow_pos hl 35) (pow_le_pow_left₀ hl.le (hs i h).1 35)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ (H^25)⁻¹))
        (by positivity : 0 ≤ (W i ^ 21)⁻¹)) hD).trans_eq (mul_assoc _ _ _).symm
  refine (sum_down_power s W cost 20 (show 0 < H/(2*L) by positivity)
    (show 0 ≤ C by unfold C; positivity) (by norm_num : (0:ℝ) ≤ 4) hx hcnt hcost).trans_eq ?_
  change 5 * 4 * C * ((H/(2*L))^21)⁻¹ =
    20 * 2^21 * D * (H^46)⁻¹ * (L ^ 14)⁻¹
  unfold C
  field_simp
  ring

#print axioms cubic_slice
end PaperII.AChart
