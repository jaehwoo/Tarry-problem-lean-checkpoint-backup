import ASharp
import AUnion
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.AChart

open Finset MeasureTheory
open PaperII.DChart (index)
open scoped Classical

theorem sharp_sum {ι : Type} {H B D : ℝ} (S : Finset ι) (large : ι → Bool)
    (U W cost : ι → ℝ) (hH : 1 ≤ H) (hB : 1 ≤ B) (hD : 0 ≤ D)
    (hu : ∀ i ∈ S, 1 ≤ U i) (hw : ∀ i ∈ S, 1 ≤ W i)
    (hr : ∀ i ∈ S, if large i then H ≤ U i * W i else U i * W i ≤ B*H)
    (hc : ∀ i ∈ S, cost i ≤ D * Weight H (U i) (W i) (large i))
    (hm : ∀ z : ℕ × ℕ, ((S.filter fun i => (index (U i), index (W i)) = z).card : ℝ) ≤ 4) :
    ∑ i ∈ S, cost i ≤ 2^27 * D * B^13 * H^(-(46:ℝ)) := by
  let L := S.filter fun i => large i = true
  let R := S.filter fun i => ¬ large i = true
  have mult (T : Finset ι) (h : T ⊆ S) (z : ℕ × ℕ) :
      ((T.filter fun i => (index (U i), index (W i)) = z).card : ℝ) ≤ 4 :=
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ h))).trans (hm z)
  have hl : L ⊆ S := filter_subset _ _
  have hs : R ⊆ S := filter_subset _ _
  have hcub := cubic_sharp L U W cost hH hD
    (fun i hi => hu i (hl hi)) (fun i hi => hw i (hl hi))
    (fun i hi => (if_pos (mem_filter.mp hi).2).mp (hr i (hl hi)))
    (fun i hi => by simpa only [(mem_filter.mp hi).2] using hc i (hl hi))
    (mult L hl)
  have hpa := parab_sharp R U W cost hH hB hD
    (fun i hi => hu i (hs hi)) (fun i hi => hw i (hs hi))
    (fun i hi => (if_neg (mem_filter.mp hi).2).mp (hr i (hs hi)))
    (fun i hi => by
      have he := Bool.eq_false_iff.mpr (mem_filter.mp hi).2
      simpa only [he] using hc i (hs hi))
    (mult R hs)
  rw [← sum_filter_add_sum_filter_not S (fun i => large i = true) cost]
  have h : 0 < H := by linarith
  rw [Real.rpow_neg h.le,show H^(46:ℝ) = H^(46:ℕ) by norm_cast]
  refine (add_le_add hcub hpa).trans ?_
  have hd : (H^48)⁻¹ ≤ (H^46)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ hH (by decide))
  have h1 : 40*2^21*D*(H^46)⁻¹ ≤ 40*2^21*D*B^13*(H^46)⁻¹ :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hB)) (by positivity)
  have h2 : 256*D*B^12*(H^48)⁻¹ ≤ 256*D*B^13*(H^46)⁻¹ :=
    mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (by decide)) (by positivity))
      hd (by positivity) (by positivity)
  linarith only [h1,h2,show 0 ≤ D*B^13*(H^46)⁻¹ by positivity]

#print axioms sharp_sum

theorem sharp_volume_union (f β : ℝ) (n : ℕ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ {ι : Type} {P K C H B D : ℝ} {Y : Set (CoefficientSpace 4)}
      (S : Finset ι) (large : ι → Bool) (U W : ι → ℝ) (V : ι → Set (CoefficientSpace 4)),
      2 ≤ P → 0 ≤ K → K ≤ P^f → 8 ≤ B → B ≤ P^n → B^80 ≤ C → 1 ≤ H → 1 ≤ D →
      (∀ i ∈ S, 1 ≤ U i) → (∀ i ∈ S, 1 ≤ W i) →
      (∀ i ∈ S, if large i then H ≤ U i * W i else U i * W i ≤ D*H) →
      (∀ i ∈ S, Frames (if large i then 2 else 3) P K β C
        (if large i then H^29*(U i)^43*(W i)^27 else H^66) H (U i) (W i) B (V i)) →
      (∀ z : ℕ × ℕ, ((S.filter fun i => (index (U i), index (W i)) = z).card : ℝ) ≤ 4) →
      Y ⊆ ⋃ i ∈ S, V i →
      coefficientMeasure 4 Y ≤ ENNReal.ofReal (2^27 * (P^E*C^6) * D^13 * H^(-(46:ℝ))) := by
  obtain ⟨E,hE,he⟩ := price f β n
  refine ⟨E,hE,?_⟩
  intro ι P K C H B D Y S large U W V hP hK hk hB hb hc hH hD hu hw hr hF hm hy
  have hp : 0 < P := by linarith
  let cost := fun i => P^E*C^6 * Weight H (U i) (W i) (large i)
  have hn (i) (hi : i ∈ S) : 0 ≤ cost i := by
    have h1 := hu i hi
    have h2 := hw i hi
    unfold cost Weight
    split <;> positivity
  have hprice (i) (hi : i ∈ S) :
      coefficientMeasure 4 (V i) ≤ ENNReal.ofReal (cost i) := by
    have h1 := hu i hi
    have h2 := hw i hi
    have hg : 0 < (if large i then H^29*(U i)^43*(W i)^27 else H^66) := by split <;> positivity
    exact he (m:=if large i then 2 else 3) (by split <;> simp) hP hK hk hB hb hc hg
      hH h1 h2 (hF i hi)
  refine (measure_mono hy).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum hprice).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg hn]
  exact ENNReal.ofReal_le_ofReal (sharp_sum S large U W cost hH hD (by positivity)
    hu hw hr (fun _ _ => le_rfl) hm)

#print axioms sharp_volume_union
end PaperII.AChart

