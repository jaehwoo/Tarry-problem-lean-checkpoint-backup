import DAllocatedMoment
import PaidPhysical

/-! II801 and II870. The chosen bins are fixed before the coefficient varies.
We sum the measurable majorants, so the allocated event itself can be arbitrary. -/
noncomputable section
open PaperI PaperII.Anchors MeasureTheory
open scoped Classical ENNReal
namespace PaperII.DChart

theorem dom_mono {k : ℕ} {κ : Type} [Fintype κ] {vol : κ → ℝ}
    {sel : CoefficientSpace k → κ → Prop} {U : Set (CoefficientSpace k)} {p A B : ℝ}
    (hv : ∀ j, 0 ≤ vol j) (hAB : A ≤ B) (h : Dominated vol sel U p A) :
    Dominated vol sel U p B := by
  intro b hb
  obtain ⟨f,hf,hdom,hi⟩ := h b hb
  exact ⟨f,hf,hdom,hi.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hAB
    (Finset.sum_nonneg fun j _ =>
      mul_nonneg (Real.rpow_nonneg (hb j) _) (Real.rpow_nonneg (hv j) _))))⟩

theorem join_bins {k : ℕ} {κ ι : Type} [Fintype κ] [DecidableEq ι]
    {U : Set (CoefficientSpace k)} {cost p : ℝ}
    (hp : 1 < p) (hc : 0 ≤ cost) (q : κ → ι) (vol : κ → ℝ) (hv : ∀ j, 0 ≤ vol j)
    (sel : CoefficientSpace k → κ → Prop)
    (h : ∀ i ∈ Finset.univ.image q, Dominated vol (fun F j => q j = i ∧ sel F j) U p cost) :
    Dominated vol sel U p (((Finset.univ.image q).card : ℝ)^p * cost) := by
  intro b hb
  let I := Finset.univ.image q
  let S := fun (i : ι) (F : CoefficientSpace k) (j : κ) => q j = i ∧ sel F j
  let f : ι → CoefficientSpace k → ℝ := fun i F =>
    ∑ j, @ite ℝ (S i F j) (Classical.propDecidable _) (b j * vol j) 0
  let M := ∑ j, b j^p * vol j^(p-(chi k:ℝ))
  have hf (i : ι) (F) : 0 ≤ f i F := by
    apply Finset.sum_nonneg
    intro j _
    split
    · exact mul_nonneg (hb j) (hv j)
    · exact le_rfl
  have major (i : ι) : ∃ g : CoefficientSpace k → ℝ≥0∞, Measurable g ∧
      (i ∈ I → ∀ F ∈ U, (ENNReal.ofReal (f i F))^p ≤ g F) ∧
      (∫⁻ F, g F ∂coefficientMeasure k) ≤ ENNReal.ofReal (cost * M) := by
    by_cases hi : i ∈ I
    · obtain ⟨g,hg,hmaj,hint⟩ := h i hi b hb
      exact ⟨g,hg,fun _ => hmaj,hint⟩
    · refine ⟨fun _ => 0,measurable_const,fun h' => (hi h').elim,?_⟩
      rw [lintegral_zero]
      exact (le_of_eq ENNReal.ofReal_zero.symm).trans (ENNReal.ofReal_le_ofReal
        (mul_nonneg hc (Finset.sum_nonneg fun j _ =>
          mul_nonneg (Real.rpow_nonneg (hb j) _) (Real.rpow_nonneg (hv j) _))))
  choose g hg hmaj hint using major
  have hsum (F : CoefficientSpace k) :
      (∑ i ∈ I, ENNReal.ofReal (f i F)) =
        ENNReal.ofReal (∑ j, if sel F j then b j * vol j else 0) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hf i F)]
    unfold f
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [Finset.sum_eq_single_of_mem (q j) (Finset.mem_image_of_mem q (Finset.mem_univ _))]
    · simp [S]
    · intro i _ hne
      simp [S,Ne.symm hne]
  have hcard : (I.card : ℝ)^(p-1) * I.card = (I.card : ℝ)^p := by
    by_cases hi : (I.card : ℝ) = 0
    · rw [hi,mul_zero,Real.zero_rpow (by linarith : p ≠ 0)]
    · rw [← Real.rpow_add_one hi,sub_add_cancel]
  let C := ENNReal.ofReal ((I.card : ℝ)^(p-1))
  refine ⟨fun F => C * ∑ i ∈ I, g i F,
    measurable_const.mul (Finset.measurable_sum _ fun i _ => hg i), ?_, ?_⟩
  · intro F hF
    rw [← hsum F]
    unfold C
    rw [← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg I.card) (by linarith : 0 ≤ p-1),
      ENNReal.ofReal_natCast]
    exact (ENNReal.rpow_sum_le_const_mul_sum_rpow I _ hp.le).trans
      (mul_le_mul_left' (Finset.sum_le_sum fun i hi => hmaj i hi F hF) _)
  · calc
      _ ≤ C * ∑ _i ∈ I, ENNReal.ofReal (cost * M) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_finset_sum I (fun i _ => hg i)]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hint i)) (zero_le C)
      _ = _ := by
        rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg I.card)]
        unfold C
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg I.card) _),
          ← mul_assoc,hcard,← mul_assoc]

#print axioms dom_mono
#print axioms join_bins
end PaperII.DChart
