import AnchorCompact
import PaidSmallEstimate
import PaidPhysical

/-! II5139–5146 on all RQ bins simultaneously for d₁ ≥ P^(-a).
No surface assignment or regular-curve tail estimate is used here. -/
noncomputable section
open PaperI PaperI.Incidence PaperI.RegularSectionDifferential PaperI.OriginalNets
open PaperI.GlobalChart PaperII.LowDegrees MeasureTheory
open scoped Classical ENNReal
namespace PaperII.Anchors

theorem not_large {κ : Type} [Fintype κ] {k t : ℕ} {P Λ : ℝ}
    {sel : CoefficientSpace k → κ → Prop} {U : Set (CoefficientSpace k)}
    (hn : ¬ Large sel U t P Λ) :
    ∀ F ∈ U, ((Finset.univ.filter (sel F)).card : ℝ) ≤ P^t*Λ :=
  fun F hF => le_of_not_gt (fun h => hn ⟨F,hF,h⟩)

theorem wide (k a : ℕ) (hk : 4 ≤ k) (hk' : k ≤ 13) (p η : ℝ)
    (hp : (chi k : ℝ)+3 < p) (hη : 0 < η)
    (hs : (1+η)*(p-1) < surfaceExponent k)
    (hr : 5 ≤ k → (1+η)*(p-1) < regularExponent k) :
    let γ := middleLoss k ((1+η)*(p-1))
    ∃ C : ℝ, ∃ m n : ℕ, 0 < C ∧
    ∀ (P Λ d₁ d₂ : ℝ), 2 ≤ P → 0 ≤ Λ → 0 < d₁ → d₁ ≤ 1 → 0 < d₂ → d₂ ≤ 1 →
      P^(-(a:ℝ)) ≤ d₁ →
    ∀ {κ : Type} [Fintype κ] (c : κ → PhysicalSpace) (B : κ → Matrix (Fin 3) (Fin 3) ℝ)
      (sel : CoefficientSpace k → κ → Prop) (U : Set (CoefficientSpace k)),
      MeasurableSet U → (∀ j, MeasurableSet {F | sel F j}) →
    ∀ (q : κ → RQBins.Bin (RQBins.scaled d₁ 2)) (g : κ → Gp)
      (A : κ → Matrix (Fin 3) (Fin 3) ℝ),
      (∀ j, IncFrame.Data (RQBins.bigScale (δ:=d₁) (l:=2) (q j)) (c j) (B j) (g j) (A j)) →
      BinPacking q g Finset.univ Λ 24 →
      (∀ F ∈ U, ∀ j, sel F j → AugmentedTranslationStopped P (augmentedPullback
        (FollowLabel.diagonalState (RQBins.bigScale (δ:=d₁) (l:=2) (q j)) F) (g j))) →
      ∀ sub : CoefficientSpace k → κ → Prop, (∀ F ∈ U, ∀ j, sub F j → sel F j) →
        Estimate (vol B) sub U p (price C m n p P Λ d₁ d₂ γ) := by
  intro γ
  obtain ⟨u,hu⟩ := small_coefficient k hk hk'
  let t := max u (compactPower a)
  obtain ⟨C,m,n,hC,h⟩ := hu t (le_max_left _ _) p η hp hη hs hr
  refine ⟨C,rqA m p,rqB n p,hC,?_⟩
  intro P Λ d₁ d₂ hP hΛ hd hd' hd₂ hd₂' hw κ _ c B sel U hU hm q g A hf hpack hstop sub hsub
  have hp1 := (physical_powers k p η hp hη hs).1
  refine paid_sum (m:=m) (n:=n) (loss:=γ) hp1 hC.le hP hΛ hd hd' hd₂ q
    (vol B) (fun _ => abs_nonneg _) sel sub hm U hU hsub ?_ le_rfl
  intro i _
  let mask := fun F j => q j = i ∧ sel F j
  have hsmall : ¬ Large mask U t P Λ := fun hlarge =>
    (not_lt.mpr hw) (large_forces_thin hP hΛ hd hd' q g hpack i sel U hstop
      (le_max_right u (compactPower a)) hlarge)
  exact h P Λ d₁ d₂ hP hΛ hd hd' hd₂ hd₂' c B mask U hU _ g A hf
    (fun F hF j hj => hstop F hF j hj.2) (not_large hsmall) mask (fun _ _ _ hj => hj)

#print axioms not_large
#print axioms wide
end PaperII.Anchors
