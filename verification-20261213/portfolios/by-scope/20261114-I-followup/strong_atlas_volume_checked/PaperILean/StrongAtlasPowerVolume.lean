import PaperILean.StrongAtlasCoefficientVolume

noncomputable section

namespace PaperI.StrongAtlas

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal
open StrongAtlasActualConstantColumn
open StrongAtlasFixedQuotient (outputComplementEquiv)

private theorem atlas_card_absorb (N : ℕ) (P : ℝ) (hP : 2≤P) :
    (N : ℝ)+1 ≤ P^N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.cast_succ,pow_succ]
    have h := mul_le_mul_of_nonneg_right hP (pow_nonneg (by linarith : 0≤P) N)
    have hn : 0≤(N:ℝ) := Nat.cast_nonneg _
    nlinarith

private theorem atlas_volume_absorb (N : ℕ) (C P : ℝ) (hP : 2≤P) :
    (N : ℝ≥0∞) / ENNReal.ofReal (P^(-C)) ≤ ENNReal.ofReal (P^(C+N)) := by
  have hp : 0<P := by linarith
  have ha : (N : ℝ) ≤ P^N := (le_add_of_nonneg_right (by norm_num)).trans (atlas_card_absorb N P hP)
  have h : (N : ℝ) / P^(-C) ≤ P^(C+N) := by
    rw [Real.rpow_neg hp.le,div_inv_eq_mul,Real.rpow_add hp,Real.rpow_natCast]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left ha (Real.rpow_nonneg hp.le C)
  simpa only [ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hp (-C)),ENNReal.ofReal_natCast]
    using ENNReal.ofReal_le_ofReal h

/-- The measurable box is expressed in the literal retained coordinates.
The coordinate permutation preserves their product Lebesgue measures. -/
theorem strong_atlas_retained_preimage_power_volume (D : ℕ) (hD : 6≤D) (w : Bool)
    (hCells : PublishedSemialgebraicCellDecomposition)
    (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQQE : PublishedQuantitativeRealQE) (C : ℝ) :
    ∃ C' : ℝ, ∀ (P : ℝ), 2≤P →
      ∀ (ψ : Tangent → Tangent) (Γ : CoefficientParameters D → ℝ)
        (U : Set (NonconstantCoefficients D)) (Q : Set (RetainedRows w D → ℝ)),
        ContDiffAt ℝ (2*D : ℕ) ψ 0 → ψ 0=0 →
        StrongAtlasRegularOn D hD w ψ Γ U → MeasurableSet U → MeasurableSet Q →
        (∀ a∈U, P^(-C) ≤ |actualRetainedJacobian D hD w ψ Γ a|) →
        volume (U ∩ (retainedActualOutput D w ψ Γ) ⁻¹' Q) ≤
          ENNReal.ofReal (P^C') * volume Q := by
  obtain ⟨N,hN⟩ := strong_atlas_coefficient_volume D hD w hCells hHardt hQQE
  refine ⟨C+N,?_⟩
  intro P hP ψ Γ U Q hψ hψ0 hReg hU hQ hLower
  classical
  let F := retainedActualOutput D w ψ Γ
  let T := retainedAtlasSquare D hD w ψ Γ
  let A := U ∩ F ⁻¹' Q
  let e : (RetainedRows w D → ℝ) ≃ᵐ NonconstantCoefficients D :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) (outputComplementEquiv w D hD).symm
  let Q' := e.symm ⁻¹' Q
  have hA : MeasurableSet A := by
    have hc : ContinuousOn F U := fun a ha => (hReg a ha).2.2.2.1.continuousAt.continuousWithinAt
    have hm := hc.measurable_piecewise continuous_zero.continuousOn hU
    have he : A = U ∩ (U.piecewise F 0) ⁻¹' Q := by
      ext a
      by_cases ha : a∈U <;> simp [A,ha]
    rw [he]
    exact hU.inter (hm hQ)
  have hQ' : MeasurableSet Q' := e.symm.measurable hQ
  have hMap : MapsTo T A Q' := by
    intro a ha
    have he (f : RetainedRows w D → ℝ) : retainedAtlasReindex D hD w f = e f := by
      funext i
      change f (outputComplementEquiv w D hD i) = e f i
      simp [e,MeasurableEquiv.coe_piCongrLeft]
    change e.symm (retainedAtlasReindex D hD w (F a)) ∈ Q
    rw [he]
    simpa only [MeasurableEquiv.symm_apply_apply] using ha.2
  have hVol : volume Q' = volume Q := by
    have hE : MeasurePreserving e (volume : Measure (RetainedRows w D → ℝ))
        (volume : Measure (NonconstantCoefficients D)) :=
      volume_measurePreserving_piCongrLeft (fun _ => ℝ) (outputComplementEquiv w D hD).symm
    have hm : Measure.map e.symm (volume : Measure (NonconstantCoefficients D)) = volume :=
      (hE.symm e).map_eq
    have hh := congrArg (fun μ : Measure (RetainedRows w D → ℝ) => μ Q) hm
    change (Measure.map e.symm (volume : Measure (NonconstantCoefficients D))) Q = volume Q at hh
    rw [Measure.map_apply e.symm.measurable hQ] at hh
    exact hh
  have hp : 0<P := by linarith
  have h := hN ψ Γ A Q' (P^(-C)) (Real.rpow_pos_of_pos hp _) hψ hψ0
    (fun a ha => hReg a ha.1) hA hQ' hMap (fun a ha => hLower a ha.1)
  rw [hVol] at h
  exact h.trans (mul_le_mul_right' (atlas_volume_absorb N C P hP) _)

end PaperI.StrongAtlas
