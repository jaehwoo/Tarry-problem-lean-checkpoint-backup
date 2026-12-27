import ACentralKeys

/-! II1054. The measure statement requires a bound for each occupied
group of labels with a common auxiliary tag, comparison and displacement
indices. It does not assume a finite number of labels. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis prodCost orderedFactor orderedRadius)
open scoped Classical ENNReal
namespace PaperII.AChart

namespace Central
open MeasureTheory
open PaperII.DChart (index)

variable {H K A Z T B D : ℝ} {ι σ : Type}

def tag (K A Z T H : ℝ) (r : ι → σ) (U V W t : ι → ℝ) (i : ι) :=
  (r i,key K A Z T H (U i) (V i) (W i) (t i))

def group (C : ι → Set (CoefficientSpace 4)) (f : ι → σ) (z : σ) :=
  {J | ∃ i, f i = z ∧ J ∈ C i}

theorem grouped_volume [Fintype σ] (r : ι → σ) (U V W t : ι → ℝ)
    (C : ι → Set (CoefficientSpace 4))
    (hH : 1 ≤ H) (hk : 1 ≤ K) (ha : K ≤ A) (hz : K ≤ Z)
    (ht : 1 ≤ T) (hB : 1 ≤ B) (hD : 0 ≤ D)
    (hu : ∀ i, 1 ≤ U i ∧ U i ≤ B*H) (hv : ∀ i, 1 ≤ V i ∧ V i ≤ B*H)
    (hw : ∀ i, 1 ≤ W i ∧ W i ≤ B*H)
    (th : ∀ i, U i*V i < K*H → Z*H ≤ V i*W i → t i ≤ B*(V i/H)*(1+U i*V i/H))
    (hc : ∀ i, coefficientMeasure 4
        (group C (tag K A Z T H r U V W t) (tag K A Z T H r U V W t i)) ≤
      ENNReal.ofReal (D * casePrice H (U i) (V i) (W i) (t i)
        (select K A Z T H (U i) (V i) (W i) (t i)))) :
    coefficientMeasure 4 (⋃ i, C i) ≤ ENNReal.ofReal
      ((Fintype.card σ : ℝ) * (5 * ((index (scales B K H) : ℝ) + 1)^4) *
        (D * ((max A Z)^9 * (H^36)⁻¹))) := by
  let f := tag K A Z T H r U V W t
  let S := (Finset.univ : Finset σ) ×ˢ grid (scales B K H)
  let L := D * ((max A Z)^9 * (H^36)⁻¹)
  have hsub : (⋃ i, C i) ⊆ ⋃ z ∈ S, group C f z := by
    intro J hJ
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hJ
    have hz' : f i ∈ S := Finset.mem_product.mpr ⟨Finset.mem_univ _,
      key_mem hH (hu i).1 (hv i).1 (hw i).1 hk ha hz hB
        (hu i).2 (hv i).2 (hw i).2 (th i)⟩
    exact Set.mem_iUnion₂.mpr ⟨f i,hz',i,rfl,hi⟩
  have he (z) (_ : z ∈ S) : coefficientMeasure 4 (group C f z) ≤ ENNReal.ofReal L := by
    by_cases h : ∃ i, f i = z
    · obtain ⟨i,rfl⟩ := h
      exact (hc i).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (selected_price hH (hu i).1 (hv i).1 (hw i).1 hk ha hz ht) hD))
    · have hempty : group C f z = ∅ :=
        by
          ext J
          exact ⟨fun ⟨i,hz',_⟩ => False.elim (h ⟨i,hz'⟩),fun hJ => False.elim hJ⟩
      rw [hempty,measure_empty]
      exact bot_le
  have hpos : 0 < max A Z := zero_lt_one.trans_le (hk.trans (ha.trans (le_max_left _ _)))
  have hl : 0 ≤ L := by unfold L; positivity
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum he).trans_eq ?_))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hl),Finset.sum_const,nsmul_eq_mul]
  simp only [S,L,Finset.card_product,Finset.card_univ,grid_card,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]

#print axioms grouped_volume
end Central
end PaperII.AChart
