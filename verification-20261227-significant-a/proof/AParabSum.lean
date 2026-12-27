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

theorem parab_slice (S : Finset ι) (U W cost : ι → ℝ)
    (hH : 1 ≤ H) (hB : 1 ≤ B) (hD : 0 ≤ D)
    (hu : ∀ i ∈ S, 1 ≤ U i) (hw : ∀ i ∈ S, 1 ≤ W i)
    (hr : ∀ i ∈ S, U i * W i ≤ B*H)
    (hc : ∀ i ∈ S, cost i ≤ D * Weight H (U i) (W i) false)
    (hm : ∀ z : ℕ × ℕ, ((S.filter fun i => (index (U i), index (W i)) = z).card : ℝ) ≤ 4)
    (n : ℕ) :
    ∑ i ∈ S.filter (fun i => index (W i) = n), cost i ≤
      128 * D * B^12 * (H^48)⁻¹ * (dyad n ^ 3)⁻¹ := by
  let L := dyad n
  have hl : 0 < L := dyad_pos n
  let s := S.filter (fun i => index (W i) = n)
  have hi (i) (h : i ∈ s) : i ∈ S := (mem_filter.mp h).1
  have hs (i) (h : i ∈ s) : L ≤ W i ∧ W i ≤ 2*L := by
    have he : index (W i) = n := (mem_filter.mp h).2
    unfold L
    rw [← he]
    exact dyad_bounds (hw i (hi i h))
  have hx (i) (h : i ∈ s) : U i ≤ B*H/L :=
    (le_div_iff₀ hl).mpr ((mul_le_mul_of_nonneg_left (hs i h).1
      (zero_le_one.trans (hu i (hi i h)))).trans (hr i (hi i h)))
  have hcnt (z : ℕ) : ((s.filter fun i => index (U i) = z).card : ℝ) ≤ 4 := by
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hm (z,n))
    intro i h
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hi i ha, Prod.ext hb (mem_filter.mp ha).2⟩
  let C := D * ((H^54)⁻¹ * B^6 * (2*L)^3)
  have hcost (i) (h : i ∈ s) : cost i ≤ C * (U i ^ 6) := by
    have hu0 := zero_lt_one.trans_le (hu i (hi i h))
    have hw0 := zero_lt_one.trans_le (hw i (hi i h))
    have hmh : max H (U i*W i) ≤ B*H := max_le
      (le_mul_of_one_le_left (zero_le_one.trans hH) hB) (hr i (hi i h))
    have hm0 := (zero_lt_one.trans_le hH).trans_le (le_max_left H (U i*W i))
    refine (hc i (hi i h)).trans ?_
    simp only [Weight,Bool.false_eq_true,if_false]
    have hwi := (hs i h).2
    calc
      _ ≤ D * ((H^66)⁻¹ * (H^2*U i^2*(2*L)*(B*H)^2)^3) := by gcongr
      _ = _ := by unfold C; field_simp; ring
  rcases s.eq_empty_or_nonempty with he | ⟨i,hi'⟩
  · change ∑ i ∈ s, cost i ≤ _
    rw [he,sum_empty]
    have := dyad_pos n
    positivity
  have ht := (hu i (hi i hi')).trans (hx i hi')
  refine (sum_up_power s U cost 5 ht (show 0 ≤ C by unfold C; positivity)
    (by norm_num : (0:ℝ) ≤ 4) (fun j hj => zero_le_one.trans (hu j (hi j hj))) hx hcnt hcost).trans_eq ?_
  change 4 * 4 * C * (B*H/L)^6 = 128 * D * B^12 * (H^48)⁻¹ * (L^3)⁻¹
  unfold C
  field_simp
  ring

#print axioms parab_slice
end PaperII.AChart
