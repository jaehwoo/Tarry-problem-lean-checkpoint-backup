import AnchorClaim

/-! A single bounded piece suffices whenever every selected fiber fits
the bounded packing budget. This includes empty catalogues and permits
arbitrarily many inactive labels. -/
noncomputable section
open MeasureTheory PaperI PaperII.LowDegrees Finset
open scoped Classical
namespace PaperII.Anchors
variable {κ : Type} [Fintype κ] {k t : ℕ} {P Λ d₁ d₂ : ℝ}

def Large (sel : CoefficientSpace k → κ → Prop) (U : Set (CoefficientSpace k))
    (t : ℕ) (P Λ : ℝ) : Prop :=
  ∃ F ∈ U, P^t*Λ < ((univ.filter (sel F)).card : ℝ)

private theorem unit_resource {α : Type} (I : Finset α)
    (hP : 2 ≤ P) (hd : 0 < d₁) (hd' : d₁ ≤ 1) :
    Resources (I.image (fun _ => 0)) (fun _ => 1) t k P d₁ := by
  have hP1 : 1 ≤ P := by linarith
  have hL : 1 ≤ 1+Real.log P+Real.log d₁⁻¹ := by
    linarith [Real.log_nonneg hP1,Real.log_nonneg ((one_le_inv₀ hd).mpr hd')]
  refine ⟨fun _ => 0,fun _ => 0,?_,?_⟩
  · intro i _
    rw [show shell 0 = 1 by norm_num [shell],Real.one_rpow]
    exact ⟨Real.rpow_le_one_of_one_le_of_nonpos hP1 (by simp),fun _ => rfl,le_rfl⟩
  · intro j n
    have ht : (I.image (fun _ => (0:ℕ))).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨_,_,rfl⟩ := mem_image.mp hx
      obtain ⟨_,_,rfl⟩ := mem_image.mp hy
      rfl
    refine le_trans ?_ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP1) (one_le_pow₀ hL))
    exact (Nat.cast_le.mpr ((card_filter_le _ _).trans ht)).trans_eq (Nat.cast_one)

theorem small (c : κ → PhysicalSpace) (B : κ → Matrix (Fin 3) (Fin 3) ℝ)
    (sel : CoefficientSpace k → κ → Prop) (U : Set (CoefficientSpace k))
    (hP : 2 ≤ P) (hd : 0 < d₁) (hd' : d₁ ≤ 1) (h : ¬ Large sel U t P Λ) :
    Geometry c B sel U t P Λ d₁ d₂ := by
  unfold Geometry
  refine ⟨sel,fun _ _ => False,fun _ _ _ hj => Or.inl hj,fun _ _ _ hj => hj,?_,?_⟩
  · unfold Ordinary
    refine ⟨fun _ _ => ∅,?_,?_⟩
    · intro j z _
      rw [measure_empty]
      exact bot_le
    intro F hF
    let J := univ.filter (sel F)
    have hj : (J.card : ℝ) ≤ P^t*Λ := le_of_not_gt (fun hx => h ⟨F,hF,hx⟩)
    refine ⟨fun _ => 0,fun _ => .inl (.inl ()),?_,?_,?_⟩
    · intro j _ hn
      exact False.elim (hn rfl)
    · intro i _
      exact le_trans (Nat.cast_le.mpr (card_filter_le J (fun _ => (0:ℕ) = i))) (hj.trans_eq (mul_one _).symm)
    · exact unit_resource (t:=t) (k:=k) J hP hd hd'
  · exact Or.inl fun _ _ _ he => he

#print axioms small
end PaperII.Anchors
