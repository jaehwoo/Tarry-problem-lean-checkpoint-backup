import ACentralCost

/-! Assemble the conditional estimate using the five original widths
and determinant powers, including the logarithmic count. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis prodCost orderedFactor orderedRadius)
open scoped Classical ENNReal
namespace PaperII.AChart

namespace Central
open PaperII.DChart (index)
variable {H K A Z T B D : ℝ} {ι σ : Type}

theorem slice_volume [Fintype σ] (r : ι → σ) (U V W t : ι → ℝ)
    (C : ι → Set (CoefficientSpace 4))
    (hH : 1 ≤ H) (hk : 1 ≤ K) (ha : K ≤ A) (hz : K ≤ Z)
    (ht : 1 ≤ T) (hB : 1 ≤ B) (hD : 0 ≤ D)
    (hu : ∀ i, 1 ≤ U i ∧ U i ≤ B*H) (hv : ∀ i, 1 ≤ V i ∧ V i ≤ B*H)
    (hw : ∀ i, 1 ≤ W i ∧ W i ≤ B*H)
    (th : ∀ i, U i*V i < K*H → Z*H ≤ V i*W i → t i ≤ B*(V i/H)*(1+U i*V i/H))
    (hc : ∀ i, coefficientMeasure 4
        (group C (tag K A Z T H r U V W t) (tag K A Z T H r U V W t i)) ≤
      ENNReal.ofReal (D * ((gain H (U i) (V i) (W i) (t i)
        (select K A Z T H (U i) (V i) (W i) (t i)))⁻¹ *
        (sliceCost H (U i) (V i) (W i) (select K A Z T H (U i) (V i) (W i) (t i)))^
          additional (select K A Z T H (U i) (V i) (W i) (t i))))) :
    coefficientMeasure 4 (⋃ i, C i) ≤ ENNReal.ofReal
      ((Fintype.card σ : ℝ) * (5 * (logFactor B K H)^4) *
        (D * ((max A Z)^9 * (H^36)⁻¹))) := by
  have hpos : 0 < max A Z := zero_lt_one.trans_le (hk.trans (ha.trans (le_max_left _ _)))
  refine (grouped_volume (K:=K) (A:=A) (Z:=Z) (D:=D) r U V W t C hH hk ha hz ht hB hD
    hu hv hw th ?_).trans ?_
  · intro i
    have h := hc i
    rw [slice_price _ _ _ _ (hv i).1] at h
    exact h
  · apply ENNReal.ofReal_le_ofReal
    have hi := index_log hB hk hH
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hi 4)
        (by norm_num)) (by positivity)) (by positivity)

#print axioms slice_volume
end Central
end PaperII.AChart
