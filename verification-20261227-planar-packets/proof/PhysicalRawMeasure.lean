import PaperILean.LowerBoxRawCoordinates
import PaperILean.AllDimCoefficientChange

/-! The exact raw-to-ordinary coefficient measure factor for S221.
The ordinary map divides by factorials; its pushforward multiplier is 576. -/
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory
namespace PaperI

abbrev lowerRawDiagonal : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.diagonal (fun i => (planarCoefficientFactor (planarCubicIndex i))⁻¹)

theorem lowerRaw_inverse_factors :
    (fun i : Fin 9 => (planarCoefficientFactor (planarCubicIndex i))⁻¹) =
      ![(1 : ℝ),1,1/2,1,1/2,1/6,1/2,1/2,1/6] := by
  funext i
  fin_cases i <;> norm_num [planarCoefficientFactor, planarCubicIndex,
    show ((3 : Fin 4) : ℕ) = 3 from rfl]

theorem lowerRaw_inverse_factor_product :
    (∏ i : Fin 9, (planarCoefficientFactor (planarCubicIndex i))⁻¹) = (576 : ℝ)⁻¹ := by
  rw [lowerRaw_inverse_factors]
  norm_num [Fin.prod_univ_succ]

theorem lower_diagonal_map_volume {ι : Type*} [Fintype ι] [DecidableEq ι] (D : ι → ℝ)
    (hprod : (∏ i, D i) = (576 : ℝ)⁻¹) :
    Measure.map (Matrix.toLin' (Matrix.diagonal D)) (volume : Measure (ι → ℝ)) =
      (576 : ℝ≥0∞) • volume := by
  have hdet : (Matrix.diagonal D).det ≠ 0 := by
    rw [Matrix.det_diagonal, hprod]
    norm_num
  have h := Real.map_matrix_volume_pi_eq_smul_volume_pi hdet
  rw [Matrix.det_diagonal, hprod] at h
  norm_num at h
  exact h

theorem lowerRawToOrdinary_measurable : Measurable lowerRawToOrdinary := by
  apply measurable_pi_lambda
  intro α
  exact (measurable_pi_apply _).div_const _

theorem map_lowerRawToOrdinary_volume :
    Measure.map lowerRawToOrdinary (volume : Measure (Fin 9 → ℝ)) =
      (576 : ℝ≥0∞) • AllDim.coefficientMeasure 2 3 := by
  let e := Equiv.ofBijective planarCubicIndex planarCubicIndex_bijective
  let R := MeasurableEquiv.piCongrLeft (fun _ : AllDim.MonomialIndex 2 3 => ℝ) e
  have hR : Measure.map R (volume : Measure (Fin 9 → ℝ)) =
      AllDim.coefficientMeasure 2 3 :=
    (volume_measurePreserving_piCongrLeft (fun _ : AllDim.MonomialIndex 2 3 => ℝ) e).map_eq
  have hD : Measurable (Matrix.toLin' lowerRawDiagonal) :=
    (Matrix.toLin' lowerRawDiagonal).continuous_of_finiteDimensional.measurable
  have hmapD : Measure.map (Matrix.toLin' lowerRawDiagonal) (volume : Measure (Fin 9 → ℝ)) =
      (576 : ℝ≥0∞) • volume := by
    exact lower_diagonal_map_volume _ lowerRaw_inverse_factor_product
  have hcomp : lowerRawToOrdinary = R ∘ Matrix.toLin' lowerRawDiagonal := by
    funext ξ α
    obtain ⟨i,rfl⟩ := planarCubicIndex_bijective.surjective α
    rw [lowerRawToOrdinary_index]
    change ξ i / planarCoefficientFactor (planarCubicIndex i) =
      R (Matrix.toLin' lowerRawDiagonal ξ) (e i)
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    simp [lowerRawDiagonal, Matrix.toLin'_apply, Matrix.mulVec_diagonal, div_eq_mul_inv, mul_comm]
  rw [hcomp, ← Measure.map_map R.measurable hD, hmapD, Measure.map_smul, hR]

end PaperI
#print axioms PaperI.map_lowerRawToOrdinary_volume
