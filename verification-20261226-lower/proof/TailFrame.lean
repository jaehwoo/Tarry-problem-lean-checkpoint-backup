import PaperILean.CoarseLinearTail
import PaperILean.TensorFrameBounds
open PaperI MeasureTheory
noncomputable section
namespace PaperII.AdaptiveTail

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
def relative (U V : PositiveFrame) (A : ℝ) : Prop :=
  ∃ D : Mat, V.val = U.val * D ∧ ∀ i j, |D i j| ≤ A

/-- Frame change at the same center. This is the ordered-coordinate Hilbert–Schmidt norm. -/
theorem jet_relative (P : CoefficientSpace 3) (c : PhysicalSpace) (U V : PositiveFrame)
    {A : ℝ} (hA : 0 ≤ A) (h : relative U V A) (n : ℕ) :
    jetTensorHSNorm P c V.val n ≤ (9*A)^n * jetTensorHSNorm P c U.val n := by
  obtain ⟨D, hd, hb⟩ := h
  have hT : affineJetTensor P c V.val n =
      (affineJetTensor P c U.val n).compContinuousLinearMap (fun _ => frameLinearMap D) := by
    ext z
    simp only [affineJetTensor, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      frameLinearMap_apply, Matrix.mulVec_mulVec, hd]
  rw [← tensorHSNorm_affineJetTensor, ← tensorHSNorm_affineJetTensor, hT]
  exact tensorHSNorm_frame_bound _ _ _ hA hb

def total (P : CoefficientSpace 3) (c : PhysicalSpace) (U : PositiveFrame) :=
   ∑ n ∈ Finset.Icc 2 3, jetTensorHSNorm P c U.val n

theorem total_eq (P : CoefficientSpace 3) (c : PhysicalSpace) (U : PositiveFrame) :
    total P c U = jetTensorHSNorm P c U.val 2 + jetTensorHSNorm P c U.val 3 := by
  have hi : Finset.Icc 2 3 = ({2,3} : Finset ℕ) := by decide
  simp [total, hi]

theorem cubic_le_total (P : CoefficientSpace 3) (c : PhysicalSpace) (U : PositiveFrame) :
    jetTensorHSNorm P c U.val 3 ≤ total P c U := by
  rw [total_eq]
  exact le_add_of_nonneg_left (jetTensorHSNorm_nonneg ..)

theorem total_relative (P : CoefficientSpace 3) (c : PhysicalSpace) (U V : PositiveFrame)
    {A M : ℝ} (hA : 1 ≤ A) (h : relative U V A) (hm : total P c U ≤ M) :
    total P c V ≤ (9*A)^3 * M := by
  have ha : 0 ≤ A := le_trans zero_le_one hA
  have hp : 1 ≤ 9 * A := by linarith
  rw [total_eq]
  calc
    _ ≤ (9*A)^3 * jetTensorHSNorm P c U.val 2 + (9*A)^3 * jetTensorHSNorm P c U.val 3 :=
      add_le_add ((jet_relative P c U V ha h 2).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp (by decide : 2 ≤ 3))
            (jetTensorHSNorm_nonneg ..))) (jet_relative P c U V ha h 3)
    _ = (9*A)^3 * total P c U := by rw [total_eq, mul_add]
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)

/-- The amplitude identity is used before discarding either class. -/
theorem split_integral {ι : Type*} (s : Finset ι) (a : PhysicalSpace → ℂ)
    (f : ι → PhysicalSpace → ℂ) (P : CoefficientSpace 3)
    (hid : ∀ x, a x = ∑ i ∈ s, f i x) (hf : ∀ i ∈ s, SmoothCompactAmplitude (f i)) :
    amplitudeIntegral a P = ∑ i ∈ s, amplitudeIntegral (f i) P := by
  let g := fun x => Complex.exp (Complex.I * (phase P x : ℂ))
  have hg : Continuous g := (continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_phase P))).cexp
  have hi : ∀ i ∈ s, Integrable (fun x => f i x * g x) physicalMeasure := by
    intro i h
    exact ((hf i h).1.continuous.mul hg).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right (f' := g) (hf i h).2)
  calc
    _ = ∫ x, ∑ i ∈ s, f i x * g x ∂physicalMeasure := by
      unfold amplitudeIntegral
      congr 1
      funext x
      rw [hid, Finset.sum_mul]
    _ = _ := integral_finset_sum s hi

#print axioms jet_relative
#print axioms total_relative
#print axioms split_integral
end PaperII.AdaptiveTail
