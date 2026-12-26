import AnchorDom

/-! II5146, 5170. A selected subcollection can be majorized by the sum of
two positive branches. No measurable choice of a branch is needed. -/
noncomputable section
open PaperI PaperI.Incidence MeasureTheory Finset
open scoped Classical ENNReal
namespace PaperII.Anchors
variable {κ : Type} [Fintype κ] {k : ℕ} {vol : κ → ℝ} {U : Set (CoefficientSpace k)}
    {sel a b : CoefficientSpace k → κ → Prop} {p A B C : ℝ}

theorem empty_majorant (hp : 1 < p)
    (h : ∀ F ∈ U, ∀ j, ¬ b F j) : Dominated vol b U p B := by
  intro w hw
  refine ⟨fun _ => 0, measurable_const, ?_, ?_⟩
  · intro F hF
    simp [h F hF, ENNReal.zero_rpow_of_pos (zero_lt_one.trans hp)]
  · simp

theorem combine (hp : 1 < p) (hA : 0 ≤ A) (hB : 0 ≤ B) (hv : ∀ j, 0 < vol j)
    (ha : Dominated vol a U p A) (hb : Dominated vol b U p B)
    (hc : ∀ F ∈ U, ∀ j, sel F j → a F j ∨ b F j)
    (hprice : (2:ℝ)^(p-1)*(A+B) ≤ C) : Estimate vol sel U p C := by
  intro w hw
  obtain ⟨f,hf,hfa,hfi⟩ := ha w hw
  obtain ⟨g,hg,hgb,hgi⟩ := hb w hw
  let T := ∑ j, w j ^ p * vol j ^ (p - (chi k : ℝ))
  have hT : 0 ≤ T := sum_nonneg fun j _ =>
    mul_nonneg (Real.rpow_nonneg (hw j) _) (Real.rpow_nonneg (hv j).le _)
  let S (e : CoefficientSpace k → κ → Prop) (F : CoefficientSpace k) :=
    ∑ j, if e F j then w j * vol j else 0
  have hs (e F) : 0 ≤ S e F := sum_nonneg fun j _ => by
    split <;> [exact mul_nonneg (hw j) (hv j).le; exact le_rfl]
  have hpow : 0 ≤ p-1 := by linarith
  have hd (F) (hF : F ∈ U) :
      (ENNReal.ofReal (S sel F)) ^ p ≤ (2:ℝ≥0∞)^(p-1) * (f F + g F) := by
    have h : S sel F ≤ S a F + S b F := by
      unfold S
      rw [← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      have h0 := mul_nonneg (hw j) (hv j).le
      have hc' := hc F hF j
      split_ifs <;> first | linarith | tauto
    have h' := ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_add (hs a F) (hs b F)] at h'
    exact (ENNReal.rpow_le_rpow h' (by linarith : 0 ≤ p)).trans
      ((ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp.le).trans
        (mul_le_mul_left' (add_le_add (hfa F hF) (hgb F hF)) _))
  refine (setLIntegral_mono (measurable_const.mul (hf.add hg)) hd).trans
    ((setLIntegral_le_lintegral U _).trans ?_)
  rw [lintegral_const_mul _ (hf.add hg),lintegral_add_left hf]
  refine (mul_le_mul_left' (add_le_add hfi hgi) _).trans ?_
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hprice hT))
  rw [mul_assoc ((2:ℝ)^(p-1)), add_mul A B T, ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^(p-1)),
    ENNReal.ofReal_add (mul_nonneg hA hT) (mul_nonneg hB hT),
    ← ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0:ℝ) ≤ 2) hpow]
  norm_num [T]

#print axioms empty_majorant
#print axioms combine
end PaperII.Anchors
