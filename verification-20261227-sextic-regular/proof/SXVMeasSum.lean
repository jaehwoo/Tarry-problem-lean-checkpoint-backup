import SXVAnnular

/-! II1285–1301 and II1407. Borel label events make both physical sums measurable.
Together with the annular bound this gives genuine membership in Lᵖ. -/
noncomputable section
open PaperI MeasureTheory
open scoped Classical ENNReal
namespace PaperII.SVChart

variable {p U V Z : ℝ}

theorem physical_measurable (D : MainAssemblyDecember.Family 6 p U V Z)
    (K : Set PhysicalSpace) (hK : IsCompact K) (R : ℝ) (hR : 2 ≤ R)
    (e : Rule D K hK R hR) (f : PhysicalSpace → ℂ) (c : ℝ)
    (hf : SmoothCompactAmplitude f) (hK' : tsupport f ⊆ K)
    (he : ∀ d j, MeasurableSet {Y | e d Y j}) :
      let L := D.c_len K hK / R
      let hL : 0 < L := div_pos (D.hc_len K hK) (by linarith)
      let θ := D.θ K hK
      let lam := sourceRegularization 2 2 R
      let hlam := sourceRegularization_pos 2 2 R le_rfl le_rfl hR
      let ρ := D.c0 K hK * Real.sqrt lam
      let γ := 1 * θ * ρ
      let hγ : 0 < γ := mul_pos (mul_pos one_pos (D.hθ K hK))
        (mul_pos (D.hc0 K hK) (Real.sqrt_pos.mpr hlam))
      let N := D.N K hK R hR
      let X := D.X K hK
      let hX := D.hX K hK
      let μ := (coefficientMeasure 6).restrict (coefficientAnnulus 6 R)
      AEStronglyMeasurable (positiveSum L θ hL N γ hγ X hX ρ f c e) μ ∧
      AEStronglyMeasurable (physicalSum L θ hL N γ hγ X hX ρ lam hlam K f e) μ := by
  intro L hL θ lam hlam ρ γ hγ N X hX μ
  have hρ : 0 < ρ := mul_pos (D.hc0 K hK) (Real.sqrt_pos.mpr hlam)
  constructor
  · apply StronglyMeasurable.aestronglyMeasurable
    unfold positiveSum
    refine Finset.stronglyMeasurable_sum _ fun d _ =>
      Finset.stronglyMeasurable_sum _ fun j _ => ?_
    exact StronglyMeasurable.ite (he d j) stronglyMeasurable_const stronglyMeasurable_const
  · apply StronglyMeasurable.aestronglyMeasurable
    unfold physicalSum
    refine Finset.stronglyMeasurable_sum _ fun d _ =>
      Finset.stronglyMeasurable_sum _ fun j _ => ?_
    refine StronglyMeasurable.ite (he d j) ?_ stronglyMeasurable_const
    exact stronglyMeasurable_coarseIndexIntegral 25 26 (by norm_num) (by norm_num)
      L θ hL N γ hγ X hX ρ 1 lam hρ hlam K f hf.1.continuous.measurable
      ((subset_tsupport f).trans hK') ⟨d,j.val⟩

theorem physical_memLp (D : MainAssemblyDecember.Family 6 p U V Z)
    (K : Set PhysicalSpace) (hK : IsCompact K) (R : ℝ) (hR : 2 ≤ R)
    (e : Rule D K hK R hR) (f : PhysicalSpace → ℂ) (c : ℝ)
    (hf : SmoothCompactAmplitude f) (hK' : tsupport f ⊆ K)
    (he : ∀ d j, MeasurableSet {Y | e d Y j})
    (hfin : annularSize D K hK R hR e f c < ⊤) :
      let L := D.c_len K hK / R
      let hL : 0 < L := div_pos (D.hc_len K hK) (by linarith)
      let θ := D.θ K hK
      let lam := sourceRegularization 2 2 R
      let hlam := sourceRegularization_pos 2 2 R le_rfl le_rfl hR
      let ρ := D.c0 K hK * Real.sqrt lam
      let γ := 1 * θ * ρ
      let hγ : 0 < γ := mul_pos (mul_pos one_pos (D.hθ K hK))
        (mul_pos (D.hc0 K hK) (Real.sqrt_pos.mpr hlam))
      let N := D.N K hK R hR
      let X := D.X K hK
      let hX := D.hX K hK
      let μ := (coefficientMeasure 6).restrict (coefficientAnnulus 6 R)
      MemLp (positiveSum L θ hL N γ hγ X hX ρ f c e) (ENNReal.ofReal p) μ ∧
      MemLp (physicalSum L θ hL N γ hγ X hX ρ lam hlam K f e) (ENNReal.ofReal p) μ := by
  obtain ⟨hpos,hosc⟩ := physical_measurable D K hK R hR e f c hf hK' he
  unfold annularSize at hfin
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hfin
  exact ⟨⟨hpos,h₁⟩,⟨hosc,h₂⟩⟩

#print axioms physical_measurable
#print axioms physical_memLp
end PaperII.SVChart
