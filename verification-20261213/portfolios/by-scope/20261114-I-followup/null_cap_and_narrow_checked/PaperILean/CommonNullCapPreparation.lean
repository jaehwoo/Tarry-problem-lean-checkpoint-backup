import PaperILean.CommonNullCapDifferential

/-! Prepare the padded cap on its ordinary horizontal flux rectangle,
then transfer the retained area to the actual physical cap. -/

namespace PaperI.CommonNullAssignment

open Set FirstOrder MeasureTheory
open scoped ContDiff ENNReal
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ShortProjectionCaps
open PaperI.GoodStrips PaperI.Preparation PaperI.ParabolicCollar
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {σ : Type} (G : Set (σ → ℝ)) := (univ : Set ℝ).Definable Language.ring G

/-- Ordinary horizontal flux net. The inputs describe the scalar functions
in the exact cap coordinates. The output uses their actual common physical
image and keeps the finite multiplicity in the denominator. -/
theorem prepare_cap_parameter_fields
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) {σ κ : Type} [Finite σ] [Fintype κ]
    (N : ℕ) (F : κ → Set ((σ ⊕ Fin 3) → ℝ)) (hF : ∀ i,RD (F i)) :
    ∃ C : ℝ,1≤C ∧ ∀ {a b z w : ℝ} {d v : Plane → ℝ} {E : Set Plane}
      {retain : Plane → Prop} {sOut DOut n : ℕ},
      (V : TransverseCollarGeometry (horizontalSeed z) (horizontalSeed z) d v E retain a b a b w sOut DOut n) →
      a<b → 0<w → ∀ (p : σ → ℝ) (f : κ → Plane → ℝ) (B : κ → ℝ),
      (∀ i,ContDiffOn ℝ ∞ (f i) (Ioo a b ×ˢ Ioo (-w) w)) →
      (∀ i,RealizesOn (F i) p (f i) (Ioo a b ×ˢ Ioo (-w) w)) →
      (∀ i q,q∈Ioo a b ×ˢ Ioo (-w) w → |f i q|≤B i) →
      ∃ G : Set Plane, MeasurableSet G ∧ G⊆Ioo a b ×ˢ Ioo (-w) w ∧
        MeasurableSet (parabolicEval (horizontalSeed z) d v '' G) ∧
        ENNReal.ofReal ((b-a)*w)≤(2*(n:ℝ≥0∞))*volume (parabolicEval (horizontalSeed z) d v '' G) ∧
        ∀ q∈G,∀ i j k,j+k≤N → |mixedJet (f i) j k q|≤C*B i/((b-a)^j*(2*w)^k) := by
  let J (j : PositiveJetIndex κ N) := mixedJetGraph (F j.val.1) j.val.2.1.val j.val.2.2.val
  have hJ (j : PositiveJetIndex κ N) : RD (J j) := mixedJetGraph_definable (hF _) ..
  obtain ⟨C,hC,hPrep⟩ := preparation_rectangle_fixed_format hDD hCell hHardt hQE N (1/2) (by norm_num) J hJ
  refine ⟨C,hC,?_⟩
  intro a b z w d v E keep sOut DOut n V hab hw p f B hSm hRead hAmp
  let A := Ioo a b ×ˢ Ioo (-w) w
  have ho : IsOpen A := isOpen_Ioo.prod isOpen_Ioo
  have hJ' (j : PositiveJetIndex κ N) (q : Plane) (hq : q∈A) (y : ℝ) :
      Sum.elim p ![q.1,q.2,y]∈J j ↔ y=positiveJet f j q :=
    mixedJetGraph_realizesOn ho (hRead _) _ _ q hq y
  obtain ⟨G,hGm,hGR,hBad,hJets⟩ := hPrep p f B a b (-w) w hab (by linarith) hSm hAmp hJ'
  obtain ⟨hIM,hIA⟩ := prepared_parabolic_rectangle_image hGm hGR _ _ _ V.differential V.derivative
    V.det_lower _ V.multiplicity
  have hArea : ENNReal.ofReal ((b-a)*w)≤volume G := by
    have hTotal : volume A=ENNReal.ofReal ((b-a)*(2*w)) := by
      simp only [A,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo]
      rw [show w- -w=2*w by ring,ENNReal.ofReal_mul (sub_nonneg.mpr hab.le)]
    have hSum := measure_diff_add_inter (μ := (volume : Measure Plane)) A hGm
    rw [inter_eq_right.mpr hGR,hTotal] at hSum
    have h₀ : volume (A \ G)≤ENNReal.ofReal ((b-a)*w) := by
      simpa only [show (1/2 : ℝ)*(b-a)*(w- -w)=(b-a)*w by ring] using hBad
    have hPlus : ENNReal.ofReal ((b-a)*w)+ENNReal.ofReal ((b-a)*w)≤
        ENNReal.ofReal ((b-a)*w)+volume G := by
      rw [← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hab.le) hw.le)
        (mul_nonneg (sub_nonneg.mpr hab.le) hw.le),
        show (b-a)*w+(b-a)*w=(b-a)*(2*w) by ring,← hSum]
      exact add_le_add_right h₀ _
    exact ENNReal.le_of_add_le_add_left ENNReal.ofReal_ne_top hPlus
  exact ⟨G,hGm,hGR,hIM,hArea.trans hIA,by simpa only [show w- -w=2*w by ring] using hJets⟩

end

end PaperI.CommonNullAssignment
