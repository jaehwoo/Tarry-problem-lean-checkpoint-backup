import ResolutionTail
import AdaptivePartition

/-! II648–665. Keep both higher norms in the trace calculation of
RecoveredComparison. The center set here includes all lattice centers. -/
open PaperI PaperII.Adaptive PaperII.CubicLocalComparison
open scoped Matrix.L2OpNorm
noncomputable section
namespace PaperII.AdaptiveTail

theorem total_twenty (F : CoefficientSpace 3) (c : PhysicalSpace)
    (B : PositiveFrame) (CX C0 R K A : ℝ) (hCX : 2 ≤ CX) (hC0 : 2 ≤ C0)
    (hR : 2 ≤ R) (hK : 1 ≤ K) (hA : 0 < A)
    (hlarge : 6*A/(C0*sourceLogScale CX 2) ≤ K)
    (hmin : ∀ U : PositiveFrame, FrameEnergy F c (cubicRegularization CX C0 R K) B.val ≤
      FrameEnergy F c (cubicRegularization CX C0 R K) U.val)
    (hlog : ∀ i : Fin 3,
      |Real.log ((frame_rightGram_posDef B).isHermitian.eigenvalues i)| ≤ A*sourceLogScale CX R) :
    total F c B ≤ 20 := by
  let lam := cubicRegularization CX C0 R K
  have hlam := cubicRegularization_pos CX C0 R K hCX hC0 hR hK
  have hKp : 0 < K := by linarith
  have htrace := sourceMatrix_abs_trace_log_le_of_eigenvalue_bounds _
    (frame_rightGram_posDef B) _ hlog
  have hw := minimizing_weightedJet_square_le_of_trace_log F c lam hlam.le B hmin _ htrace
  have hscale : lam * sourceLogScale CX R ≤ K⁻¹*(C0*sourceLogScale CX 2)⁻¹ := by
    have hid : lam = K⁻¹ * sourceRegularization CX C0 R := by
      change cubicRegularization CX C0 R K = _
      rw [cubicRegularization, sourceRegularization, div_eq_mul_inv]
    rw [hid, mul_assoc]
    exact mul_le_mul_of_nonneg_left (sourceRegularization_scale_bound CX C0 hCX hC0 R hR)
      (inv_nonneg.mpr hKp.le)
  have hprod : 6*A*(K⁻¹*(C0*sourceLogScale CX 2)⁻¹) ≤ 1 := by
    calc
      _ = (6*A/(C0*sourceLogScale CX 2))/K := by ring
      _ ≤ _ := (div_le_one hKp).mpr hlarge
  have hsmall := (mul_le_mul_of_nonneg_left hscale (show 0 ≤ 6*A by positivity)).trans hprod
  have hw₄ := hw.trans (show _ ≤ (4:ℝ) by linarith only [hsmall])
  have hsum := jet_sum_le_of_weighted_square_bound F c B.val 4 (by norm_num) hw₄
  exact hsum.trans_eq (by norm_num)

theorem uniform_total (U : Set PhysicalSpace) (hU : Bornology.IsBounded U)
    (CX C₀ : ℝ) (hCX : 2 ≤ CX) (hC₀ : 2 ≤ C₀) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ R K : ℝ, 2 ≤ R → K₀ ≤ K →
    ∀ P : CoefficientSpace 3, coefficientEuclideanNorm P ≤ 2*R → ∀ x ∈ U,
    ∀ B : PositiveFrame, (∀ E : PositiveFrame,
      FrameEnergy P x (cubicRegularization CX C₀ R K) B.val ≤
      FrameEnergy P x (cubicRegularization CX C₀ R K) E.val) → total P x B ≤ 20 := by
  obtain ⟨A,hA,hlog⟩ := minimizing_log_eigenvalues_bound 3 U hU CX hCX
  refine ⟨max 1 (6*A/(C₀*sourceLogScale CX 2)),le_max_left _ _,?_⟩
  intro R K hR hK P hP x hx B hB
  obtain ⟨hk,hlarge⟩ := max_le_iff.mp hK
  exact total_twenty P x B CX C₀ R K A hCX hC₀ hR hk hA hlarge
    hB (hlog R hR P hP x hx _ (cubicRegularization_pos _ _ _ _ hCX hC₀ hR hk).le B hB)

theorem log_lower {CX R : ℝ} (hx : 2 ≤ CX) (hr : 2 ≤ R) : 1 ≤ Real.log (CX*R) := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  have h4 : 1 ≤ Real.log ((2:ℝ)*2) := by
    rw [Real.log_mul (by norm_num) (by norm_num)]
    norm_num at h
    linarith
  exact h4.trans (Real.log_le_log (by norm_num)
    (mul_le_mul hx hr (by norm_num) (by linarith)))

theorem relative_two (B J : PositiveFrame) (h : ‖B.val⁻¹ * J.val‖ ≤ 2) :
    euclideanFrameOperatorNorm (B.val⁻¹ * J.val) ≤ 2 := by
  apply (euclideanFrameOperatorNorm_le_iff _ _ (by norm_num)).mpr
  intro v
  have e := relativeFrame_normalized_bound B J 2 h (J.val.mulVec v)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul J.val (isUnit_iff_ne_zero.mpr J.property.ne'), Matrix.one_mulVec] at e
  exact e

theorem uniform_amplitude (a : PhysicalSpace → ℂ) (ha : SmoothCompactAmplitude a) (N : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ CN a N A := by
  have each (n : ℕ) : ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n a x‖ ≤ C :=
    (ha.2.iteratedFDeriv (𝕜 := ℝ) n).exists_bound_of_continuous
      (ha.1.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr (le_top : (n : ENat) ≤ ⊤)))
  choose C hC using each
  have hp (n : ℕ) : 0 ≤ C n := (norm_nonneg _).trans (hC n 0)
  refine ⟨∑ n ∈ Finset.range (N+1), C n, Finset.sum_nonneg (fun i _ => hp i), ?_⟩
  intro n hn x
  exact (hC n x).trans (Finset.single_le_sum (f := C) (fun k _ => hp k)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))

#print axioms uniform_total
#print axioms log_lower
#print axioms relative_two
#print axioms uniform_amplitude
end PaperII.AdaptiveTail
