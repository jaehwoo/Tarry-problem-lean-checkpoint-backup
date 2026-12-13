import PaperILean.GaussScaleConversion
import PaperILean.OriginalWideRibbonFixedFrame
import PaperILean.RawJetUniformBounds

/-! In the short scale range the complete original coefficient window
already gives the exact two Gauss volume exponents with a fixed power loss. -/

noncomputable section
namespace PaperI.GaussVolume

open MeasureTheory Set GaussScaleConversion
open scoped ENNReal

theorem gauss_anchored_coefficient_window_cap {k : ℕ} (winPow : ℕ) {P : ℝ} (hP : 2≤P)
    (anchor : Fin 6 → ℝ) (window E : Set (CoefficientSpace k))
    (hE : E⊆window) (hWindow : ∀ F∈window, coefficientEuclideanNorm F≤P^(winPow:ℝ)) :
    volume ((fun F => originalUpperCoefficientPullback F anchor) '' E) ≤
      ENNReal.ofReal (P^((winPow+1)*Fintype.card (MonomialIndex k))) := by
  classical
  rw [WideRibbon.original_upper_pullback_volume]
  let B : ℝ := P^winPow
  let box : Set (CoefficientSpace k) := Set.Icc (fun _ => -B) (fun _ => B)
  have hB : 0≤B := by dsimp [B]; positivity
  have hSub : E⊆box := by
    intro F hF
    have hNorm : ‖F‖≤B := (coefficient_pi_norm_le_euclidean F).trans
      (by simpa only [Real.rpow_natCast] using hWindow F (hE hF))
    constructor <;> intro i
    · exact (abs_le.mp ((show |F i|≤‖F‖ by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm F i).trans hNorm)).1
    · exact (abs_le.mp ((show |F i|≤‖F‖ by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm F i).trans hNorm)).2
  have hBox : volume box=ENNReal.ofReal ((2*B)^Fintype.card (MonomialIndex k)) := by
    change volume (Set.Icc (fun _ : MonomialIndex k => -B) (fun _ => B)) = _
    rw [Real.volume_Icc_pi]
    simp only [sub_neg_eq_add,← two_mul,Finset.prod_const,Finset.card_univ]
    rw [ENNReal.ofReal_pow (by positivity)]
  apply (measure_mono hSub).trans
  rw [hBox, pow_mul P (winPow+1), pow_succ P winPow]
  apply ENNReal.ofReal_le_ofReal
  apply pow_le_pow_left₀ (by positivity)
  change 2*B≤B*P
  rw [mul_comm 2 B]
  exact mul_le_mul_of_nonneg_left hP hB

private theorem short_exponent_cost {P L W a b : ℝ} {T p q c : ℕ}
    (hP : 2≤P) (hW : 1≤W) (hWL : W≤L) (hL : L≤P^T) (ha : a≤(p:ℝ)) (hb : b≤(q:ℝ)) :
    P^c≤P^(c+(2*T*p+T*q))*((L*W)^(-a)*(L/W)^(-b)) := by
  let S := L*W
  let K := L/W
  have hL1 : 1≤L := hW.trans hWL
  have hW0 : 0<W := by linarith
  have hL0 : 0<L := by linarith
  have hS0 : 0<S := mul_pos hL0 hW0
  have hK0 : 0<K := div_pos hL0 hW0
  have hS1 : 1≤S := one_le_mul_of_one_le_of_one_le hL1 hW
  have hK1 : 1≤K := (le_div_iff₀ hW0).2 (by simpa using hWL)
  have hSbound : S≤P^(2*T) := by
    rw [mul_comm 2 T,pow_mul,pow_two]
    exact mul_le_mul hL (hWL.trans hL) hW0.le (by positivity)
  have hKbound : K≤P^T := (div_le_self hL0.le hW).trans hL
  have hS_pow : S^a≤P^(2*T*p) := by
    refine (Real.rpow_le_rpow_of_exponent_le hS1 ha).trans ?_
    rw [Real.rpow_natCast,pow_mul P (2*T)]
    exact pow_le_pow_left₀ hS0.le hSbound _
  have hK_pow : K^b≤P^(T*q) := by
    refine (Real.rpow_le_rpow_of_exponent_le hK1 hb).trans ?_
    rw [Real.rpow_natCast,pow_mul P T]
    exact pow_le_pow_left₀ hK0.le hKbound _
  change P^c≤P^(c+(2*T*p+T*q))*(S^(-a)*K^(-b))
  calc
    _ = P^c*(S^a*K^b)*(S^(-a)*K^(-b)) := by
      rw [mul_assoc,Real.rpow_neg hS0.le,Real.rpow_neg hK0.le,
        mul_comm ((S^a)⁻¹),← mul_inv_rev]
      rw [mul_inv_cancel₀ (by positivity),mul_one]
    _ ≤ P^c*(P^(2*T*p)*P^(T*q))*(S^(-a)*K^(-b)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul hS_pow hK_pow (by positivity) (by positivity)) (by positivity)
    _ = _ := by rw [← pow_add,← pow_add]

/-- Both literal anchored chart subsets inherit the original short-strip cap.
The exponent is uniform in the normal order and independent of the subsets. -/
theorem gauss_short_source_chart_caps (k T winPow : ℕ) :
    ∃ C : ℕ, ∀ (m : ℕ) {P L W : ℝ}, 2≤P → 1≤W → W≤L → L≤P^T →
      ∀ (anchor : Fin 6 → ℝ) (window E Eg Ew : Set (CoefficientSpace k)),
      E⊆window → Eg⊆E → Ew⊆E →
      (∀ F∈window, coefficientEuclideanNorm F≤P^(winPow:ℝ)) →
      volume ((fun F => originalUpperCoefficientPullback F anchor) '' Eg) ≤
        ENNReal.ofReal (P^C*((L*W)^(-beta k m)*(L/W)^(-gammaGrid k))) ∧
      volume ((fun F => originalUpperCoefficientPullback F anchor) '' Ew) ≤
        ENNReal.ofReal (P^C*((L*W)^(-beta k m)*(L/W)^(-gammaWeighted k m))) := by
  obtain ⟨p,hp⟩ := exists_nat_ge (a k)
  obtain ⟨q,hq⟩ := exists_nat_ge (tau k+(k:ℝ)^2/2)
  let c := (winPow+1)*Fintype.card (MonomialIndex k)
  refine ⟨c+(2*T*p+T*q),?_⟩
  intro m P L W hP hW hWL hL anchor window E Eg Ew hE hg hw hWindow
  have hβ : beta k m≤(p:ℝ) := by
    unfold beta G
    have hs : 0≤sR (degree k m) := by unfold sR; positivity
    have hk : 0≤(k:ℝ)*((k:ℝ)+2)/2 := by positivity
    linarith
  have hτ : 0≤tau k := by
    unfold tau tR
    positivity
  have hG : gammaGrid k≤(q:ℝ) := by
    unfold gammaGrid
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hU : gammaWeighted k m≤(q:ℝ) := by
    unfold gammaWeighted Delta
    have hD : 0≤tR (degree k m) := by unfold tR; positivity
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  exact ⟨(gauss_anchored_coefficient_window_cap winPow hP anchor window Eg (hg.trans hE) hWindow).trans
    (ENNReal.ofReal_le_ofReal (short_exponent_cost hP hW hWL hL hβ hG)),
    (gauss_anchored_coefficient_window_cap winPow hP anchor window Ew (hw.trans hE) hWindow).trans
    (ENNReal.ofReal_le_ofReal (short_exponent_cost hP hW hWL hL hβ hU))⟩

end PaperI.GaussVolume
