import DJoin

/-! II1285–1301 and II1407. Take the p-th roots of the measurable majorants
before summing over shapes. The bound uses Minkowski without a cardinality
loss or a requirement that the allocation rule be measurable. -/
noncomputable section
open PaperI MeasureTheory
open scoped Classical ENNReal
namespace PaperII.SVChart

theorem sum_majorants {ι : Type} [Fintype ι] {p : ℝ} (hp : 1 < p)
    (U : Set (CoefficientSpace 6)) (g : ι → CoefficientSpace 6 → ℝ)
    (hg : ∀ i F, 0 ≤ g i F) (T : ι → ℝ)
    (h : ∀ i, ∃ f : CoefficientSpace 6 → ℝ≥0∞, Measurable f ∧
      (∀ F ∈ U, (ENNReal.ofReal (g i F))^p ≤ f F) ∧
      (∫⁻ F, f F ∂coefficientMeasure 6) ≤ ENNReal.ofReal (T i))
    (hT : ∀ i, 0 ≤ T i) :
    eLpNorm (fun F => ∑ i, g i F) (ENNReal.ofReal p) ((coefficientMeasure 6).restrict U) ≤
      ENNReal.ofReal (∑ i, (T i)^(p⁻¹)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  choose f hf hdom hint using h
  let u (i : ι) (F : CoefficientSpace 6) := (f i F)^(p⁻¹)
  let N (v : CoefficientSpace 6 → ℝ≥0∞) :=
    (∫⁻ F, v F ^ p ∂coefficientMeasure 6) ^ (1 / p)
  have hu (i : ι) : Measurable (u i) := (hf i).pow_const _
  have hN : N 0 = 0 := by
    simp [N, ENNReal.zero_rpow_of_pos hp0, ENNReal.zero_rpow_of_pos (inv_pos.mpr hp0)]
  have htriangle : N (∑ i, u i) ≤ ∑ i, N (u i) :=
    Finset.le_sum_of_subadditive_on_pred N Measurable hN
      (fun _ _ ha hb => ENNReal.lintegral_Lp_add_le ha.aemeasurable hb.aemeasurable hp.le)
      (fun _ _ ha hb => ha.add hb) u (fun i _ => hu i)
  have hmeas : Measurable (fun F => ((∑ i, u i) F) ^ p) := by
    simp_rw [Finset.sum_apply]
    exact (Finset.measurable_sum _ fun i _ => hu i).pow_const _
  refine le_trans ?_ (htriangle.trans ?_)
  · rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
    apply ENNReal.rpow_le_rpow _ (one_div_nonneg.mpr hp0.le)
    refine (setLIntegral_mono hmeas ?_).trans (setLIntegral_le_lintegral U _)
    intro F hF
    apply ENNReal.rpow_le_rpow _ hp0.le
    rw [Real.enorm_eq_ofReal (Finset.sum_nonneg fun i _ => hg i F),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => hg i F), Finset.sum_apply]
    exact Finset.sum_le_sum fun i _ => (ENNReal.le_rpow_inv_iff hp0).mpr (hdom i F hF)
  · rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Real.rpow_nonneg (hT i) _)]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold N u
    simp_rw [ENNReal.rpow_inv_rpow hp0.ne', one_div]
    rw [← ENNReal.ofReal_rpow_of_nonneg (hT i) (inv_nonneg.mpr hp0.le)]
    exact ENNReal.rpow_le_rpow (hint i) (inv_nonneg.mpr hp0.le)

#print axioms sum_majorants
end PaperII.SVChart
