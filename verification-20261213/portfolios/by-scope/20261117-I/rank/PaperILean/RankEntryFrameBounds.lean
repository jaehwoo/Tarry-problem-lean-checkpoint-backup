import PaperILean.RankEntryTangentComparison
import PaperILean.RankEntryCenteredComparison
import PaperILean.OriginalModelBoxAdmissibility

/-! Quantitative bounds for both actual centering frames, their relative
normalizer, and the original augmented translation stop. -/

namespace PaperI.RankEntryFrameBounds

open RankEntryTangentComparison RankEntryModelShift RankEntryActualAxis

noncomputable def frame {k : ℕ} (F : CoefficientSpace k) (n : ℕ) (u : ℝ) : Fin 6 → ℝ :=
  normalFrame u (tangentSlope F n u eY) (tangentSlope F n u eZ)

private theorem eY_norm : ‖eY‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  fin_cases i <;> simp [eY]

private theorem eZ_norm : ‖eZ‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  fin_cases i <;> simp [eZ]

private theorem frameNorm {u a b T : ℝ} (hT : 0 ≤ T)
    (hu : |u| ≤ T) (ha : |a| ≤ T) (hb : |b| ≤ T) : ‖normalFrame u a b‖ ≤ T := by
  rw [pi_norm_le_iff_of_nonneg hT]
  intro i
  fin_cases i <;> simp [normalFrame,Real.norm_eq_abs,hu,ha,hb,hT]

theorem normalFrame_inv (u a b : ℝ) :
    originalUpperAffineInv (normalFrame u a b) = normalFrame (-u) (-a) (-b) := by
  ext i
  fin_cases i <;> simp [normalFrame,originalUpperAffineInv]

theorem tangentSlope_bound {k : ℕ} (F : CoefficientSpace k) (n : ℕ) (u κ M : ℝ)
    (hκ : 0 < κ) (hp : κ ≤ |originalNormalPhase F (n+1) (axis u)|)
    (hM : ‖fderiv ℝ (originalNormalPhase F n) (axis u)‖ ≤ M) (e : PhysicalSpace) (he : ‖e‖ ≤ 1) :
    |tangentSlope F n u e| ≤ M/κ := by
  have hM0 := (norm_nonneg _).trans hM
  have hnum := (ContinuousLinearMap.le_opNorm (fderiv ℝ (originalNormalPhase F n) (axis u)) e).trans
    (by simpa using mul_le_mul hM he (norm_nonneg _) hM0)
  rw [tangentSlope,abs_div,abs_neg]
  rw [Real.norm_eq_abs] at hnum
  exact (div_le_div_of_nonneg_right hnum (abs_nonneg _)).trans (div_le_div_of_nonneg_left hM0 hκ hp)

theorem frame_bound {k : ℕ} (F : CoefficientSpace k) (n : ℕ) (u κ M R : ℝ)
    (hκ : 0 < κ) (hR : 0 ≤ R) (hu : |u| ≤ R)
    (hp : κ ≤ |originalNormalPhase F (n+1) (axis u)|)
    (hM : ‖fderiv ℝ (originalNormalPhase F n) (axis u)‖ ≤ M) :
    ‖frame F n u‖ ≤ R+M/κ ∧ ‖originalUpperAffineInv (frame F n u)‖ ≤ R+M/κ := by
  have hM0 := (norm_nonneg _).trans hM
  have ha := tangentSlope_bound F n u κ M hκ hp hM eY eY_norm
  have hb := tangentSlope_bound F n u κ M hκ hp hM eZ eZ_norm
  have hN : 0 ≤ M/κ := div_nonneg hM0 hκ.le
  have hT : 0 ≤ R+M/κ := by positivity
  constructor
  · exact frameNorm hT (by linarith) (by linarith) (by linarith)
  · rw [frame, normalFrame_inv]
    apply frameNorm hT <;> rw [abs_neg] <;> linarith

theorem relative_frame_bound {k : ℕ} (F G : CoefficientSpace k) (n : ℕ) (u v κ L M : ℝ)
    (hκ : 0 < κ)
    (hp : κ ≤ |originalNormalPhase F (n+1) (axis v)|)
    (hq : κ ≤ |originalNormalPhase G (n+1) (axis u)|)
    (hL : ‖fderiv ℝ (originalNormalPhase F n) (axis v)-fderiv ℝ (originalNormalPhase G n) (axis u)‖ ≤ L)
    (hM : ‖fderiv ℝ (originalNormalPhase G n) (axis u)‖ ≤ M) :
    let g := frame F n v
    let g₀ := frame G n u
    let h := normalFrame (v-u) (tangentSlope F n v eY-tangentSlope G n u eY)
      (tangentSlope F n v eZ-tangentSlope G n u eZ)
    originalUpperAffineComp g₀ h=g ∧ ‖h‖ ≤ |v-u| + L/κ + M*L/(κ*κ) := by
  dsimp only
  refine ⟨RankEntryCenteredComparison.normalFrame_add _ _ _ _ _ _, ?_⟩
  have hL0 := (norm_nonneg _).trans hL
  have hM0 := (norm_nonneg _).trans hM
  have hA := slope_comparison F G n u v κ L M hκ hp hq hL hM eY eY_norm
  have hB := slope_comparison F G n u v κ L M hκ hp hq hL hM eZ eZ_norm
  have hDiv1 : 0 ≤ L/κ := by positivity
  have hDiv2 : 0 ≤ M*L/(κ*κ) := by positivity
  exact frameNorm (by positivity) (by linarith) (by linarith [abs_nonneg (v-u)])
    (by linarith [abs_nonneg (v-u)])

end PaperI.RankEntryFrameBounds
