import PaperILean.OriginalGaussRootFrameTransport
import PaperILean.OriginalGaussCutCollars

/-! The actual local branch in the normalized frame, transported to the
unchanged original F coordinates. This establishes quantitative root
continuation before the separate full-parent inequalities are imposed. -/
noncomputable section
namespace PaperI
open Filter Metric Set
open scoped Topology

abbrev OriginalGaussPlane := Fin 2 → ℝ

theorem originalGaussParameterTranslate_eq_add (g : Fin 6 → ℝ) (a : OriginalGaussPlane) :
    originalGaussParameterTranslate g a = a + ![g 0,g 5] := by
  ext i
  fin_cases i <;> rfl

private theorem gaussFrameField_projection (c Y : OriginalGaussPlane → ℝ) (a : OriginalGaussPlane) :
    (![originalGaussFrameField c Y a 0,originalGaussFrameField c Y a 5] : OriginalGaussPlane) = a := by
  ext i
  fin_cases i <;> rfl

private theorem gaussFrameField_transport_zero (c Y : OriginalGaussPlane → ℝ) (a : OriginalGaussPlane) :
    originalGaussRootTransport (originalGaussFrameField c Y a) 0 0 =
      ![c ![Y a,a 1],Y a] := by
  ext i
  fin_cases i <;> simp [originalGaussRootTransport,originalGaussFrameField,originalGaussNormalFrame]

/-- The original selected root, with its full normalized phase supplied by
I845-I859, determines a unique local branch germ on a common quantitative
Gauss ball. Only the two original root equations are asserted on the full
ball by this theorem. -/
theorem originalGauss_actual_affine_root_continuation (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (m : ℕ), 2 ≤ m → m ≤ k / 2 →
      ∀ (F : CoefficientSpace k) (c Y : OriginalGaussPlane → ℝ) (a : OriginalGaussPlane) (H K : ℝ),
      1 ≤ H → 1 ≤ K →
      ContDiffAt ℝ 2 c ![Y a,a 1] →
      (∀ᶠ v in 𝓝 (![Y a,a 1] : OriginalGaussPlane),
        originalNormalPhase F (m-1) (originalNormalLift c v) = 0) →
      originalGaussCy c ![Y a,a 1] = a 0 →
      let κ := originalNormalPhase F m (originalNormalLift c ![Y a,a 1])
      let r := originalGaussR c ![Y a,a 1]
      let g := originalGaussFrameField c Y a
      let J := originalUpperCoefficientPullback F g
      κ ≠ 0 → r ≠ 0 → |κ⁻¹| ≤ K → |r⁻¹| ≤ K →
      coefficientEuclideanNorm J ≤ H →
      let B := 2 * K^3 * C * H
      let D := C * H
      let ρ := 1 / (4 * B * D)
      let η := ρ / (4 * B * D)
      ∃ b : OriginalGaussPlane → OriginalGaussPlane, b 0 = 0 ∧
        ContinuousOn b (ball 0 η) ∧
        (∀ q ∈ ball (0 : OriginalGaussPlane) η,
          originalGaussParameterEquations F (m-1) (a+q,originalGaussRootTransport g q (b q)) = 0 ∧
            ‖b q‖ ≤ 2 * B * D * ‖q‖ ∧ ‖b q‖ ≤ ρ / 2) ∧
        (∀ q ∈ ball (0 : OriginalGaussPlane) η, ∀ w ∈ closedBall (0 : OriginalGaussPlane) ρ,
          originalGaussParameterEquations F (m-1) (a+q,originalGaussRootTransport g q w) = 0 → w = b q) ∧
        let b₀ := fun q => originalGaussRootTransport g (q-a) (b (q-a))
        b₀ a = ![c ![Y a,a 1],Y a] ∧ ContinuousOn b₀ (ball a η) := by
  obtain ⟨C,hC,h⟩ := originalGauss_local_real_root_of_conditioned_pivots k
  refine ⟨C,hC,?_⟩
  intro m hm hmk F c Y a H K hH hK hc hroot hslope κ r g J hk hr hKi hri hF
  obtain ⟨hroot0,hdet⟩ := originalGauss_frameField_centered_root F hm c Y a hc hroot hslope hk hr
  obtain ⟨b,hb0,hb,hrootb,hunique⟩ := h m hm hmk J H K κ r hH hK hF hk hr hKi hri hdet
    (originalGaussParameterEquations_zero J (m-1) 0 0 hroot0)
  have hcenter (q : OriginalGaussPlane) :
      originalGaussParameterTranslate g q = a+q := by
    rw [originalGaussParameterTranslate_eq_add]
    change q + ![originalGaussFrameField c Y a 0,originalGaussFrameField c Y a 5] = a+q
    rw [gaussFrameField_projection,add_comm]
  refine ⟨b,hb0,hb,?_,?_,?_⟩
  · intro q hq
    rw [← hcenter q,← originalGauss_equations_fixed_frame F (by omega)]
    exact hrootb q hq
  · intro q hq w hw hzero
    apply hunique q hq w hw
    rwa [originalGauss_equations_fixed_frame F (by omega),hcenter]
  · have hsub : Continuous fun q : OriginalGaussPlane => q - a := continuous_id.sub continuous_const
    let η : ℝ := (1 / (4 * (2 * K^3 * C * H) * (C * H))) /
      (4 * (2 * K^3 * C * H) * (C * H))
    have hmap : MapsTo (fun q : OriginalGaussPlane => q-a) (ball a η) (ball 0 η) := by
      intro q hq
      simpa only [mem_ball,dist_zero_right,← dist_eq_norm] using hq
    have hb' := hb.comp hsub.continuousOn hmap
    constructor
    · simp only [sub_self,hb0]
      exact gaussFrameField_transport_zero c Y a
    · apply continuousOn_pi.mpr
      intro i
      fin_cases i
      · exact (((((continuous_apply 0).comp_continuousOn hb').add
          (continuousOn_const.mul ((continuous_apply 1).comp_continuousOn hb'))).add
            (continuousOn_const.mul (((continuous_apply 1).comp hsub).continuousOn))).add continuousOn_const)
      · exact (((continuous_apply 1).comp_continuousOn hb').add
          (continuousOn_const.mul (((continuous_apply 1).comp hsub).continuousOn))).add continuousOn_const

end PaperI
