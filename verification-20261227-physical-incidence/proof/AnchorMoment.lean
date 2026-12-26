import AnchorGroup
import AnchorHull
import AnchorDom

/-! II5139–5147. Incidence on the original coefficient measure.
The scale q appears only on the coefficient events of the original label.
Their bounds include the determinant character. -/
noncomputable section
open PaperI PaperI.Incidence MeasureTheory Finset
open scoped Classical ENNReal
namespace PaperII.Anchors
variable {κ τ : Type} [Fintype κ] [Countable τ] {k : ℕ}
    {p η D Q W B : ℝ} {vol : κ → ℝ} {U : Set (CoefficientSpace k)}
    {sel : CoefficientSpace k → κ → Prop}

theorem unbanded (hp : 1 < p) (hD : 0 ≤ D) (hQ : 0 ≤ Q)
    (hW : 0 ≤ W) (hB : 0 ≤ B) (hv : ∀ j, 0 < vol j)
    (s u : τ → ℝ) (hs : ∀ t, 0 < s t) (hu : ∀ t, 0 ≤ u t)
    (E : κ → τ → Set (CoefficientSpace k))
    (hE : ∀ j t, coefficientMeasure k (E j t) ≤
      ENNReal.ofReal (W * vol j ^ (-(chi k : ℝ)) * u t))
    (hG : ∀ F ∈ U, Grouped (univ.filter (sel F)) s (fun j t => F ∈ E j t) D Q η)
    (hcost : ∀ I : Finset τ, ∑ t ∈ I, s t ^ ((1+η)*(p-1)) * u t ≤ B) :
    Dominated vol sel U p ((D*Q)^(p-1)*(W*B)) := by
  let q := (1+η)*(p-1)
  choose f hf he hm using fun j => envelope (coefficientMeasure k) (E j)
    (fun t => s t ^ q) u (W * vol j ^ (-(chi k : ℝ))) B
    (fun _ => Real.rpow_nonneg (hs _).le _) hu
    (mul_nonneg hW (Real.rpow_nonneg (hv _).le _)) (hE j) hcost
  intro b hb
  let a := fun j => b j * vol j
  have ha (j) : 0 ≤ a j := mul_nonneg (hb j) (hv j).le
  let C := (D*Q)^(p-1)
  have hC : 0 ≤ C := Real.rpow_nonneg (mul_nonneg hD hQ) _
  let g (j : κ) (F : CoefficientSpace k) := ENNReal.ofReal (a j ^ p) * f j F
  have hg (j) : Measurable (g j) := measurable_const.mul (hf j)
  have hsum : Measurable (fun F => ∑ j, g j F) := Finset.measurable_sum _ (fun j _ => hg j)
  have hbound (F) (hF : F ∈ U) :
      (ENNReal.ofReal (∑ j, if sel F j then b j * vol j else 0))^p ≤
      ENNReal.ofReal C * ∑ j, g j F := by
    let J := univ.filter (sel F)
    obtain ⟨c,hc,h⟩ := grouped_bound hp hD hs (hG F hF) a ha
    rw [← Finset.sum_filter,ENNReal.ofReal_rpow_of_nonneg (sum_nonneg fun j _ => ha j)
      (zero_le_one.trans hp.le)]
    refine (ENNReal.ofReal_le_ofReal h).trans ?_
    rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_sum_of_nonneg
      (fun j _ => mul_nonneg (Real.rpow_nonneg (hs _).le _) (Real.rpow_nonneg (ha j) _))]
    refine mul_le_mul_left' ?_ _
    refine le_trans ?_ (sum_le_sum_of_subset (subset_univ J) (f := fun j => g j F))
    refine Finset.sum_le_sum fun j hj => ?_
    rw [mul_comm,ENNReal.ofReal_mul (Real.rpow_nonneg (ha j) _)]
    exact mul_le_mul_left' (he j _ _ (hc j hj)) _
  refine ⟨fun F => ENNReal.ofReal C * ∑ j, g j F, measurable_const.mul hsum, hbound, ?_⟩
  rw [lintegral_const_mul _ hsum,lintegral_finset_sum _ (fun j _ => hg j),
    mul_assoc ((D*Q)^(p-1)) (W*B), ENNReal.ofReal_mul hC]
  refine mul_le_mul_left' ?_ _
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun j _ =>
    mul_nonneg (mul_nonneg hW hB)
      (mul_nonneg (Real.rpow_nonneg (hb j) _) (Real.rpow_nonneg (hv j).le _)))]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold g
  rw [lintegral_const_mul _ (hf j)]
  refine (mul_le_mul_left' (hm j) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (ha j) _)]
  congr 1
  unfold a
  rw [Real.mul_rpow (hb j) (hv j).le, sub_eq_add_neg p (chi k : ℝ),
    Real.rpow_add (hv j)]
  ring

#print axioms unbanded
end PaperII.Anchors

