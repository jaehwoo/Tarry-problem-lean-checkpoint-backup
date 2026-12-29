import HLACentralSum
import DBandDisplacement

/-! II1592–1633. Count the four displacement indices, retaining the extra
interchange scale X only on its two branches. The bound on the exact
displacement t is the estimate of I1641. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis prodCost orderedFactor orderedRadius)
open scoped Classical ENNReal
namespace PaperII.LAChart

namespace Central
open PaperII.DChart (index)

variable {H U V W K A Z T t B : ℝ}

def auxScale (W t : ℝ) : Regime → ℝ
  | .swapMixed | .swapCubic => max 1 (t*W)
  | _ => 1

def scales (B K H : ℝ) := B^3*H*(1+K)

def key (K A Z T H U V W t : ℝ) :=
  let q := select K A Z T H U V W t
  (q,index U,index V,index W,index (auxScale W t q))

def grid (D : ℝ) :=
  let S := Finset.range (index D + 1)
  (Finset.univ : Finset Regime) ×ˢ S ×ˢ S ×ˢ S ×ˢ S

theorem grid_card (D : ℝ) : (grid D).card = 5 * (index D + 1)^4 := by
  have hc : Fintype.card Regime = 5 := by decide
  simp only [grid,Finset.card_product,Finset.card_univ,hc,Finset.card_range]
  ring

theorem key_mem (hH : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W)
    (hk : 1 ≤ K) (ha : K ≤ A) (hz : K ≤ Z) (hB : 1 ≤ B)
    (uh : U ≤ B*H) (vh : V ≤ B*H) (wh : W ≤ B*H)
    (th : U*V < K*H → Z*H ≤ V*W → t ≤ B*(V/H)*(1+U*V/H)) :
    key K A Z T H U V W t ∈ grid (scales B K H) := by
  have h := zero_lt_one.trans_le hH
  have b := zero_lt_one.trans_le hB
  have h1 : B*H ≤ scales B K H := by
    unfold scales
    exact (mul_le_mul_of_nonneg_right (le_self_pow₀ hB (by decide : (3:ℕ) ≠ 0)) h.le).trans
      (le_mul_of_one_le_right (by positivity) (by linarith only [hk]))
  have h2 : 1 ≤ scales B K H := hu.trans (uh.trans h1)
  have hs : U*V < K*H → Z*H ≤ V*W → max 1 (t*W) ≤ scales B K H := by
    intro h3 h4
    apply max_le h2
    have hv' := (div_le_iff₀ h).mpr vh
    have hr := (div_le_iff₀ h).mpr h3.le
    calc
      _ ≤ B*(V/H)*(1+U*V/H)*W := mul_le_mul_of_nonneg_right (th h3 h4) (by positivity)
      _ ≤ B*B*(1+K)*(B*H) := by gcongr
      _ = _ := by unfold scales; ring
  have hw' : auxScale W t (select K A Z T H U V W t) ≤ scales B K H := by
    have hr := select_allowed hH ha hz T U V W t
    generalize select K A Z T H U V W t = q at hr ⊢
    cases q <;> simp only [Allowed,auxScale] at hr ⊢
    · exact h2
    · exact h2
    · exact h2
    · exact hs hr.2.1 hr.1
    · exact hs hr.2.1 hr.1
  have hm {x : ℝ} (hx : x ≤ scales B K H) :
      index x ∈ Finset.range (index (scales B K H) + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (Nat.floor_mono hx)))
  simp only [grid,key,Finset.mem_product]
  exact ⟨Finset.mem_univ _,hm (uh.trans h1),hm (vh.trans h1),hm (wh.trans h1),hm hw'⟩

#print axioms grid_card
#print axioms key_mem
end Central
end PaperII.LAChart
end

/-! II1592–1633. The measure statement requires a bound for each occupied
group of labels with a common auxiliary tag, comparison and displacement
indices. It does not assume a finite number of labels. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis prodCost orderedFactor orderedRadius)
open scoped Classical ENNReal
namespace PaperII.LAChart

namespace Central
open MeasureTheory
open PaperII.DChart (index)

variable {H K A Z T B D : ℝ} {ι σ : Type}

def tag (K A Z T H : ℝ) (r : ι → σ) (U V W t : ι → ℝ) (i : ι) :=
  (r i,key K A Z T H (U i) (V i) (W i) (t i))

def group (C : ι → Set (CoefficientSpace 11)) (f : ι → σ) (z : σ) :=
  {J | ∃ i, f i = z ∧ J ∈ C i}

theorem grouped_volume [Fintype σ] (r : ι → σ) (U V W t : ι → ℝ)
    (C : ι → Set (CoefficientSpace 11))
    (hH : 1 ≤ H) (hk : 1 ≤ K) (ha : K ≤ A) (hz : K ≤ Z)
    (ht : 1 ≤ T) (hB : 1 ≤ B) (hD : 0 ≤ D)
    (hu : ∀ i, 1 ≤ U i ∧ U i ≤ B*H) (hv : ∀ i, 1 ≤ V i ∧ V i ≤ B*H)
    (hw : ∀ i, 1 ≤ W i ∧ W i ≤ B*H)
    (th : ∀ i, U i*V i < K*H → Z*H ≤ V i*W i → t i ≤ B*(V i/H)*(1+U i*V i/H))
    (hc : ∀ i, coefficientMeasure 11
        (group C (tag K A Z T H r U V W t) (tag K A Z T H r U V W t i)) ≤
      ENNReal.ofReal (D * casePrice H (U i) (V i) (W i) (t i)
        (select K A Z T H (U i) (V i) (W i) (t i)))) :
    coefficientMeasure 11 (⋃ i, C i) ≤ ENNReal.ofReal
      ((Fintype.card σ : ℝ) * (5 * ((index (scales B K H) : ℝ) + 1)^4) *
        (D * ((max A Z)^9 * (H^1139)⁻¹))) := by
  let f := tag K A Z T H r U V W t
  let S := (Finset.univ : Finset σ) ×ˢ grid (scales B K H)
  let L := D * ((max A Z)^9 * (H^1139)⁻¹)
  have hsub : (⋃ i, C i) ⊆ ⋃ z ∈ S, group C f z := by
    intro J hJ
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hJ
    have hz' : f i ∈ S := Finset.mem_product.mpr ⟨Finset.mem_univ _,
      key_mem hH (hu i).1 (hv i).1 (hw i).1 hk ha hz hB
        (hu i).2 (hv i).2 (hw i).2 (th i)⟩
    exact Set.mem_iUnion₂.mpr ⟨f i,hz',i,rfl,hi⟩
  have he (z) (_ : z ∈ S) : coefficientMeasure 11 (group C f z) ≤ ENNReal.ofReal L := by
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
end PaperII.LAChart
end

/-! II1592–1633. Products of the stated five slice widths, with the
transverse costs for e and b. The determinant factors omit the numerical
constants. In the linear branch H/V is retained before cancellation. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis prodCost orderedFactor orderedRadius)
open scoped Classical ENNReal
namespace PaperII.LAChart

namespace Central
open PaperII.DChart (index index_bounds)

def sliceCost (H U V W : ℝ) : Regime → ℝ
  | .mixed => (U*H*(H*max U W)*V*W)*V
  | .linear => U*(U*V)*(U*H)*H*(H/V)
  | .chain => U*(U*V)*(U*V*W)*(V*W)*W
  | .swapMixed | .swapCubic => (U*(H*W)*V*(V*W)*W)*U

def gain (H U V W t : ℝ) : Regime → ℝ
  | .mixed => H^1305
  | .linear => H^1145*U^581*V^3
  | .chain => U^640*V^1160*W^639
  | .swapMixed => H^1163*W^9
  | .swapCubic => H^1163*W^9*(t*W)^577

def additional : Regime → ℕ
  | .chain => 2
  | _ => 3

theorem slice_price (H U W t : ℝ) {V : ℝ} (hv : 1 ≤ V) (q : Regime) :
    (gain H U V W t q)⁻¹ * (sliceCost H U V W q)^additional q = casePrice H U V W t q := by
  have v := zero_lt_one.trans_le hv
  cases q <;> simp only [gain,sliceCost,additional,casePrice,mixed,linear,chain,swapMixed,swapCubic]
  · ring
  · rw [show U*(U*V)*(U*H)*H*(H/V) = H^3*U^3 by field_simp; ring]
  · ring
  · ring
  · ring

def logFactor (B K H : ℝ) := (3*Real.log B + Real.log H + Real.log (1+K))/Real.log 2 + 1

theorem index_log {B K H : ℝ} (hB : 1 ≤ B) (hk : 1 ≤ K) (hH : 1 ≤ H) :
    (index (scales B K H) : ℝ) + 1 ≤ logFactor B K H := by
  have h1 : 1 ≤ scales B K H := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) hH) (by linarith)
  have h := Real.log_le_log (by positivity) (index_bounds h1).1
  rw [Real.log_pow,scales,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_ofNat] at h
  exact add_le_add_right ((le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr h) 1

#print axioms slice_price
#print axioms index_log
end Central
end PaperII.LAChart
end

/-! Assemble the conditional estimate using the five original widths
and determinant powers, including the logarithmic count. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis prodCost orderedFactor orderedRadius)
open scoped Classical ENNReal
namespace PaperII.LAChart

namespace Central
open PaperII.DChart (index)
variable {H K A Z T B D : ℝ} {ι σ : Type}

theorem slice_volume [Fintype σ] (r : ι → σ) (U V W t : ι → ℝ)
    (C : ι → Set (CoefficientSpace 11))
    (hH : 1 ≤ H) (hk : 1 ≤ K) (ha : K ≤ A) (hz : K ≤ Z)
    (ht : 1 ≤ T) (hB : 1 ≤ B) (hD : 0 ≤ D)
    (hu : ∀ i, 1 ≤ U i ∧ U i ≤ B*H) (hv : ∀ i, 1 ≤ V i ∧ V i ≤ B*H)
    (hw : ∀ i, 1 ≤ W i ∧ W i ≤ B*H)
    (th : ∀ i, U i*V i < K*H → Z*H ≤ V i*W i → t i ≤ B*(V i/H)*(1+U i*V i/H))
    (hc : ∀ i, coefficientMeasure 11
        (group C (tag K A Z T H r U V W t) (tag K A Z T H r U V W t i)) ≤
      ENNReal.ofReal (D * ((gain H (U i) (V i) (W i) (t i)
        (select K A Z T H (U i) (V i) (W i) (t i)))⁻¹ *
        (sliceCost H (U i) (V i) (W i) (select K A Z T H (U i) (V i) (W i) (t i)))^
          additional (select K A Z T H (U i) (V i) (W i) (t i))))) :
    coefficientMeasure 11 (⋃ i, C i) ≤ ENNReal.ofReal
      ((Fintype.card σ : ℝ) * (5 * (logFactor B K H)^4) *
        (D * ((max A Z)^9 * (H^1139)⁻¹))) := by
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
end PaperII.LAChart
end
