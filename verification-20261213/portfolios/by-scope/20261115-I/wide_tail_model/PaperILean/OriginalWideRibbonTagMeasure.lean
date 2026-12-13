import PaperILean.OriginalWideRibbonWidthProducts
import PaperILean.OriginalWidePointCover

/-! Counting the fixed tags with the original common area and the exact
width products. This interface consumes the actual fixed local slice maps. -/

noncomputable section
namespace PaperI.WideRibbon
open MeasureTheory Set OrderMSlice OrderMIncidence OriginalHaarWindowMeasures
open scoped ENNReal

theorem fixed_tag_coefficient_volume_outer {ι : Type} [Fintype ι] {k : ℕ}
    (E : Set (CoefficientSpace k)) (G : Set (PhysicalCoordinates k))
    (a₀ : ℝ≥0∞) (ha₀ : a₀≠0) (haTop : a₀≠∞)
    (hgood : ∀ F∈E, a₀≤(volume : Measure Center) {v | (F,v)∈G})
    (Gtag : ι → Set (PhysicalCoordinates k)) (hcover : G⊆⋃ i,Gtag i)
    (M : ℝ≥0∞) (hbound : ∀ i, volume (Gtag i)≤M) :
    volume E≤(Fintype.card ι:ℝ≥0∞)*(M/a₀) := by
  let U := ⋃ i,Gtag i
  let V := toMeasurable volume U
  have hV : MeasurableSet V := measurableSet_toMeasurable _ _
  let E' : Set (CoefficientSpace k) := {F | a₀≤(volume : Measure Center) {v | (F,v)∈V}}
  have hE' : MeasurableSet E' := measurableSet_le measurable_const (measurable_measure_prodMk_left hV)
  have hEE : E⊆E' := fun F hF => (hgood F hF).trans (measure_mono (fun v hv =>
    subset_toMeasurable volume U (hcover hv)))
  rw [div_eq_mul_inv,← mul_assoc,← div_eq_mul_inv]
  apply (ENNReal.le_div_iff_mul_le (Or.inl ha₀) (Or.inl haTop)).2
  rw [mul_comm (volume E) a₀]
  calc
    _ ≤ a₀*volume E' := mul_le_mul_left' (measure_mono hEE) _
    _ ≤ volume V := good_endpoint_lower E' hE' V hV a₀ (fun _ h => h)
    _ = volume U := measure_toMeasurable _
    _ ≤ ∑' i, volume (Gtag i) := measure_iUnion_le _
    _ ≤ (Fintype.card ι:ℝ≥0∞)*M := by
      rw [tsum_fintype]
      exact (Finset.sum_le_sum (fun i _ => hbound i)).trans_eq (by simp)

theorem wide_volume_from_same_good_tags {ι : Type} [Fintype ι] {k m : ℕ}
    (hk : 10≤k) (hm : 2≤m) (hmK : m≤k/2)
    {P w H : ℝ} (hP : 2≤P) (hH : 1≤H) (hWH : H≤w)
    (boxPow tagPow pointPow seedPow : ℕ)
    (E : Set (CoefficientSpace k))
    (G : Set (PhysicalCoordinates k))
    (a₀ : ℝ≥0∞) (ha₀ : a₀≠0) (haTop : a₀≠∞)
    (hgood : ∀ F∈E, a₀≤(volume : Measure Center) {v | (F,v)∈G})
    (X : ι → PointFactorInputs k m .null hm (by omega))
    (B : ι → ℝ) (C : ι → ℝ≥0∞)
    (hWin : ∀ i, MeasurableSet (X i).originalWindow)
    (hB : ∀ i, 0≤B i) (hbounded : ∀ i p, p∈(X i).S →
      coefficientEuclideanNorm (zeroNormal _ p.1.1)≤B i)
    (hHaar : ∀ i J g₀, subgroupHaar (activeSubgroup .null)
      (orbitCosetWindow (activeSubgroup .null) (X i).originalWindow J g₀ false)≤C i)
    (hCover : G ⊆ ⋃ i, haarIncidence .null (rowIndex .null hm (by omega)) '' (X i).S)
    (h₁ : ∀ i, volume (X i).outputBox ≤ ENNReal.ofReal (P^boxPow *
      (scalarWidthProduct k m w H * curvatureWidthProduct (derivativeDegree k m) w H)))
    (h₂ : ∀ i, ENNReal.ofReal (4 * (k.factorial:ℝ)^4 * (B i)^4) * C i *
      ((X i).multiplicity:ℝ≥0∞) * ENNReal.ofReal (X i).lowerJacobian⁻¹ ≤
      ENNReal.ofReal (P^tagPow*H^((determinantLoss (derivativeDegree k m):ℕ):ℝ)))
    (h₃ : ∀ i, (X i).candidateArea ≤ a₀*ENNReal.ofReal (P^pointPow*H^(2:ℝ)))
    (h₄ : (Fintype.card ι:ℝ)≤P^seedPow*H^(2*(k:ℝ)-1)) :
    volume E≤ENNReal.ofReal (P^(boxPow+tagPow+pointPow+seedPow)*
      w^(-transverseExponent k m)*H^(-longitudinalExponent k m)) := by
  have hP' : 0<P := by linarith
  have hH' : 0<H := by linarith
  have hw' : 0<w := hH'.trans_le hWH
  let D := derivativeDegree k m
  let W := scalarWidthProduct k m w H * curvatureWidthProduct D w H
  let S := P^boxPow*W
  let J := P^tagPow*H^((determinantLoss D:ℕ):ℝ)
  let A := P^pointPow*H^(2:ℝ)
  let M := ENNReal.ofReal J*ENNReal.ofReal S*ENNReal.ofReal A
  have hW : 0≤W := by
    dsimp [W,D]
    rw [scalar_width_product_exact hm (by omega) hw' hH',
      curvature_width_product_exact ((by norm_num : (6:ℕ)≤7).trans (derivativeDegree_at_least_seven hk hm hmK)) hw' hH']
    positivity
  have hSn : 0≤S := by dsimp [S]; positivity
  have hJn : 0≤J := by dsimp [J]; positivity
  have hAn : 0≤A := by dsimp [A]; positivity
  have hTag (i : ι) : volume (haarIncidence .null (rowIndex .null hm (by omega)) '' (X i).S) ≤ M*a₀ := by
    have hi := joint_point_factor_image (X i) (hWin i) (B i) (hB i) (hbounded i) (C i) (hHaar i)
    refine hi.trans ?_
    unfold jointPointFactorOutput
    calc
      _ = (ENNReal.ofReal (4*(k.factorial:ℝ)^4*(B i)^4)*C i*
          ((X i).multiplicity:ℝ≥0∞)*ENNReal.ofReal (X i).lowerJacobian⁻¹) *
          volume (X i).outputBox*(X i).candidateArea := by ac_rfl
      _ ≤ ENNReal.ofReal J*ENNReal.ofReal S*(a₀*ENNReal.ofReal A) := by
        exact mul_le_mul' (mul_le_mul' (h₂ i) (h₁ i)) (h₃ i)
      _ = M*a₀ := by unfold M; ac_rfl
  have hf := fixed_tag_coefficient_volume_outer E G a₀ ha₀ haTop hgood _ hCover (M*a₀) hTag
  rw [ENNReal.mul_div_cancel_right ha₀ haTop] at hf
  refine hf.trans ?_
  calc
    _ ≤ ENNReal.ofReal (P^seedPow*H^(2*(k:ℝ)-1))*M := by
      apply mul_le_mul_right'
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal h₄
    _ = _ := by
      unfold M
      rw [← ENNReal.ofReal_mul hJn, ← ENNReal.ofReal_mul (mul_nonneg hJn hSn),
        ← ENNReal.ofReal_mul (by positivity : 0≤P^seedPow*H^(2*(k:ℝ)-1))]
      congr 1
      dsimp [J,S,A,W,D]
      rw [mul_assoc (P^(boxPow+tagPow+pointPow+seedPow)),← wide_ribbon_five_factors k m hw' hH',
        pow_add,pow_add,pow_add,scalar_width_product_exact hm (by omega) hw' hH',
        curvature_width_product_exact ((by norm_num : (6:ℕ)≤7).trans (derivativeDegree_at_least_seven hk hm hmK)) hw' hH']
      ring

end PaperI.WideRibbon
