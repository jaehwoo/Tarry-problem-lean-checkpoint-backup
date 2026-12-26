import QuarticExhaustion

/-! II2532–2547 and II2971–2980. The cover uses the original labels.
Before choosing one piece for a label, count it with full multiplicity
in every piece that admits it. Widths may be smaller than one. -/
noncomputable section
open PaperI PaperII.LowDegrees MeasureTheory Finset
open scoped Classical ENNReal
namespace PaperII.Quartic
variable {κ : Type} {t : ℕ} {P Λ : ℝ}

/-- The event E j m n is anchored at j and includes every allowed
piece with dyadic area exponent m and aspect exponent n. -/
def Surface (c : κ → PhysicalSpace) (B : κ → Matrix (Fin 3) (Fin 3) ℝ)
    (sel : CoefficientSpace 4 → κ → Prop) (U : Set (CoefficientSpace 4))
    (t : ℕ) (P Λ : ℝ) : Prop :=
  ∃ (A : ℝ) (E : κ → ℤ → ℤ → Set (CoefficientSpace 4)),
    0 < A ∧ cost A ≤ P^t ∧
    (∀ j m n, 0 ≤ n → Certificates (coefficientMeasure 4) (E j m n) (shell m) (shell n) A) ∧
    ∀ F ∈ U, ∃ (I : Finset ℕ) (l w : ℕ → ℤ) (C : ℕ → Finset κ),
      (∀ i ∈ I, w i ≤ l i ∧ P^(-(t:ℝ)/2) ≤ shell (w i) ∧
        ((C i).card : ℝ) ≤ P^t*Λ * (shell (l i) * shell (w i))) ∧
      (∀ n, ((I.filter (fun i => w i = n)).card : ℝ) ≤ P^t) ∧
      ∀ j, sel F j → ∃ i ∈ I, j ∈ C i ∧
        affineCoefficientMap 4 (c j) (B j) F ∈ E j (l i+w i) (l i-w i)

theorem aspect_lower {n : ℤ} (hn : 0 ≤ n) : 1 ≤ shell n := by
  unfold shell
  exact one_le_zpow₀ (by norm_num) hn

theorem width_scales {l w : ℤ} (hP : 2 ≤ P) (hl : w ≤ l)
    (hw : P^(-(t:ℝ)/2) ≤ shell w) :
    P^(-(t:ℝ)) ≤ shell w ∧
    P^(-(t:ℝ)) ≤ shell (l+w) ∧ P^(-(t:ℝ)) ≤ shell (l-w) ∧
    shell w ^ (2:ℝ) ≤ shell (l+w) ∧
    shell (l+w) = shell l * shell w ∧ shell (l-w) = shell l / shell w := by
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  have hlo : P^(-(t:ℝ)) ≤ shell w :=
    (Real.rpow_le_rpow_of_exponent_le hP1 (by linarith [Nat.cast_nonneg (α:=ℝ) t])).trans hw
  have hsub := aspect_lower (sub_nonneg.mpr hl)
  have he : shell (l+w) = shell l * shell w := zpow_add₀ (by norm_num : (2:ℝ) ≠ 0) l w
  have hdiv : shell (l-w) = shell l / shell w := zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0) l w
  have hle : shell w ≤ shell l := by
    rw [hdiv] at hsub
    exact (one_le_div (shell_pos w)).mp hsub
  have hsq : shell w ^ (2:ℝ) ≤ shell (l+w) := by
    rw [Real.rpow_two, sq, he]
    exact mul_le_mul_of_nonneg_right hle (shell_pos w).le
  refine ⟨hlo,?_,(Real.rpow_le_one_of_one_le_of_nonpos hP1 (by simp)).trans hsub,hsq,he,hdiv⟩
  have h0 := Real.rpow_le_rpow (Real.rpow_nonneg hP0.le _) hw (by norm_num : (0:ℝ) ≤ 2)
  rw [← Real.rpow_mul hP0.le, div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h0
  exact h0.trans hsq

theorem select_cover (J : Finset κ) (I : Finset ℕ) (C : ℕ → Finset κ)
    (W : ℕ → ℤ) (accepted : κ → ℕ → Prop)
    (hcov : ∀ j ∈ J, ∃ i ∈ I, j ∈ C i ∧ accepted j i) :
    ∃ f : κ → ℕ, (∀ j ∈ J, accepted j (f j)) ∧ J.image f ⊆ I ∧
      (∀ i, (J.filter (fun j => f j = i)).card ≤ (C i).card) ∧
      ∀ n, ((J.image f).filter (fun i => W i = n)).card ≤ (I.filter (fun i => W i = n)).card := by
  choose! f hf using hcov
  have hsub : J.image f ⊆ I := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (hf j hj).1
  refine ⟨f,fun j hj => (hf j hj).2.2,hsub,?_,?_⟩
  · intro i
    apply card_le_card
    intro j hj
    obtain ⟨h1,h2⟩ := mem_filter.mp hj
    exact h2 ▸ (hf j h1).2.1
  · intro n
    exact card_le_card (filter_subset_filter _ hsub)

#print axioms aspect_lower
#print axioms width_scales
#print axioms select_cover
end PaperII.Quartic
