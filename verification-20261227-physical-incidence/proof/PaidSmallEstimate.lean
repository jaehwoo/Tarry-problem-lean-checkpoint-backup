import AnchorShort
import PaidWindow

/-! II5132–5172. A small active fiber is a single bounded piece. Every
original-anchor box and every determinant condition follows from the
stopped states and their RQ data, for one common choice of t₀. -/
noncomputable section
open PaperI PaperI.Incidence PaperI.RegularSectionDifferential PaperI.OriginalNets
open PaperII.LowDegrees MeasureTheory
open scoped Classical ENNReal
namespace PaperII.Anchors

theorem data_det_ne {ℓ : Fin 3 → ℝ} {c : PhysicalSpace}
    {B A : Matrix (Fin 3) (Fin 3) ℝ} {g : Gp}
    (h : IncFrame.Data ℓ c B g A) : B.det ≠ 0 := by
  have hp : 0 < (B*A⁻¹).det := by
    rw [h.linear,Matrix.det_mul,IncFrame.upper_det,mul_one]
    exact IncFrame.diag_pos h.pos
  intro he
  rw [Matrix.det_mul,he,zero_mul] at hp
  exact lt_irrefl _ hp

theorem small_coefficient (k : ℕ) (hk : 4 ≤ k) (hk' : k ≤ 13) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → ∀ p η : ℝ, (chi k : ℝ)+3 < p → 0 < η →
    (1+η)*(p-1) < surfaceExponent k →
    (5 ≤ k → (1+η)*(p-1) < regularExponent k) →
    let γ := middleLoss k ((1+η)*(p-1))
    ∃ C : ℝ, ∃ m n : ℕ, 0 < C ∧
    ∀ (P Λ d₁ d₂ : ℝ), 2 ≤ P → 0 ≤ Λ → 0 < d₁ → d₁ ≤ 1 → 0 < d₂ → d₂ ≤ 1 →
    ∀ {κ : Type} [Fintype κ] (c : κ → PhysicalSpace) (B : κ → Matrix (Fin 3) (Fin 3) ℝ)
      (sel : CoefficientSpace k → κ → Prop) (U : Set (CoefficientSpace k)),
      MeasurableSet U →
      ∀ (ℓ : κ → Fin 3 → ℝ) (g : κ → Gp) (A : κ → Matrix (Fin 3) (Fin 3) ℝ),
      (∀ j, IncFrame.Data (ℓ j) (c j) (B j) (g j) (A j)) →
      (∀ F ∈ U, ∀ j, sel F j → AugmentedTranslationStopped P
        (augmentedPullback (FollowLabel.diagonalState (ℓ j) F) (g j))) →
      (∀ F ∈ U, ((Finset.univ.filter (sel F)).card : ℝ) ≤ P^t*Λ) →
      ∀ sub : CoefficientSpace k → κ → Prop, (∀ F ∈ U, ∀ j, sub F j → sel F j) →
        Estimate (vol B) sub U p (price C m n p P Λ d₁ d₂ γ) := by
  obtain ⟨t₀,box⟩ := anchor_box k
  refine ⟨t₀,?_⟩
  intro t ht p η hp hη hs hr γ
  obtain ⟨C,m,n,hC,h⟩ := coefficient k t hk hk' p η hp hη hs hr
  refine ⟨C,m,n,hC,?_⟩
  intro P Λ d₁ d₂ hP hΛ hd hd' hd₂ hd₂' κ _ c B sel U hU ℓ g A hf hstop hcard
  obtain ⟨X,_,hX,hbox⟩ := box P hP
  have hvol := hX.trans (ENNReal.ofReal_le_ofReal
    (pow_le_pow_right₀ (by linarith : 1 ≤ P) ht))
  have hn : ¬ Large sel U t P Λ := by
    rintro ⟨F,hF,hlt⟩
    exact not_lt_of_ge (hcard F hF) hlt
  exact h P Λ d₁ d₂ hP hΛ hd hd' hd₂ hd₂' c B sel U hU
    (fun j => data_det_ne (hf j))
    ⟨X,hvol,fun F hF j hj => hbox (hf j) F (hstop F hF j hj)⟩
    (small c B sel U hP hd hd' hn)

#print axioms data_det_ne
#print axioms small_coefficient
end PaperII.Anchors
