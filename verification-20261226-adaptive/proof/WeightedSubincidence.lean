import CubicEvaluation
import WeightedRegular

/-! Proposition 3.12, II527–550. One physical jet supplies both estimates. -/
noncomputable section
open PaperI PaperII.Regular MeasureTheory
namespace PaperII.DifferentialWeight

theorem window_of_realizes {P : CoefficientSpace 3} {c : PhysicalSpace}
    {B : PositiveFrame} {f : Jet} {H K : ℝ}
    (h : Realizes (PaperI.phase P) (frameOf c B) f) (hl : ‖f.1‖ ≤ H)
    (hq : ‖f.2‖ ≤ K) :
    linearJetEuclideanNorm P c B.val ≤ H ∧
    jetTensorHSNorm P c B.val 2 + jetTensorHSNorm P c B.val 3 ≤ 2*K := by
  have he := h.unique (cubicArray_realizes P c B)
  obtain ⟨l,q,t⟩ := cubicArray_norms P c B
  rw [← he] at l q t
  rw [← l,← q,← t,two_mul]
  exact ⟨hl,add_le_add ((norm_fst_le f.2).trans hq) ((norm_snd_le f.2).trans hq)⟩

/-- The constants are fixed before the label family, measurable subclasses and p.
The higher-jet cap K bounds each HS norm. It is fixed independently of scales. -/
theorem weighted_subincidence (R₀ K : ℝ) (hR : 1 ≤ R₀) (hK : 1 ≤ K) :
    ∃ Creg Cwin : ℝ, 0 < Creg ∧ 0 ≤ Cwin ∧
      ∀ {ι β : Type*} [Fintype β] (J : Finset ι) (bin : ι → β) (j : ι → Label)
        (a : PhysicalSpace → ℂ) (E : ι → Set (CoefficientSpace 3))
        (shape : β → Sides) (q : ι → Pose) (C A L Cmesh c T θ r H σ R p : ℝ),
      0 ≤ C → 0 ≤ A → (∀ x, ‖a x‖ ≤ A) → 0 < L →
      (∀ i ∈ J, Bump L (j i)) →
      0 ≤ Cmesh → 0 < c → 0 ≤ T → 0 < θ → 0 < r → c*θ*r ≤ 1 →
      1 ≤ H → 0 < σ → σ ≤ 1 → 1 ≤ p →
      (Fintype.card β : ℝ) ≤ Cmesh * T * (θ^3)⁻¹ →
      (∀ i ∈ J, MeasurableSet (E i)) →
      RegularLabels J bin j E shape q R₀ K c θ r H σ →
      let Ω := fun i => (j i).weight a C
      let U := cap (factor (weightBound C A L) Cmesh Creg c) T θ r H σ
      (∀ P, mass J Ω E P ≤ U) ∧
      IntegrableOn (fun P => mass J Ω E P ^ p) (coefficientAnnulus 3 R) (coefficientMeasure 3) ∧
      (∫ P in coefficientAnnulus 3 R, mass J Ω E P ^ p ∂coefficientMeasure 3) ≤
        U ^ (p-1) * (Cwin * H^3) * Z J j a C := by
  obtain ⟨Creg,Cwin,hrg,hwin,hw⟩ := weighted_regular R₀ K (2*K) hR hK
  refine ⟨Creg,Cwin,hrg,hwin,?_⟩
  intro ι β _ J bin j a E shape q C A L Cmesh c T θ r H σ R p hC hA ha hL hφ
    hmesh hc hT hθ hr hscale hH hσ hσ' hp hcard hmeas g
  refine hw J bin j a E shape q C A L Cmesh c T θ r H σ R p hC hA ha hL hφ
    hmesh hc hT hθ hr hscale hH hσ hσ' hp hcard hmeas ?_ g
  intro i hi P hP
  obtain ⟨f,hf,hl,hq,_⟩ := g.jets i hi P hP
  exact window_of_realizes hf hl hq

#print axioms window_of_realizes
#print axioms weighted_subincidence
