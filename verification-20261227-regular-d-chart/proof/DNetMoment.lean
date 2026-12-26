import QuarticMoment

/-! II796–799. Apply the ordinary estimate to the regular d-chart
selection only. The short levels use the original stopped window. -/
noncomputable section
open PaperI PaperI.Incidence PaperI.OriginalNets PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors MeasureTheory
open scoped Classical ENNReal
open PaperII.Quartic
namespace PaperII.DChart

theorem branch_moment (p η : ℝ)
    (hp : (chi 4 : ℝ)+3 < p) (hη : 0 < η)
    (hs : (1+η)*(p-1) < surfaceExponent 4) :
    let γ := middleLoss 4 ((1+η)*(p-1))
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → ∃ C : ℝ, ∃ m n : ℕ, 0 < C ∧
    ∀ (P Λ d₁ d₂ : ℝ), 2 ≤ P → 0 ≤ Λ → 0 < d₁ → d₁ ≤ 1 → 0 < d₂ → d₂ ≤ 1 →
    ∀ {κ : Type} [Fintype κ] (c : κ → PhysicalSpace) (B A : κ → Matrix (Fin 3) (Fin 3) ℝ)
      (ℓ : κ → Fin 3 → ℝ) (g : κ → Gp) (sel : CoefficientSpace 4 → κ → Prop)
      (U : Set (CoefficientSpace 4)),
      (∀ j, (B j).det ≠ 0) → (∀ j, IncFrame.Data (ℓ j) (c j) (B j) (g j) (A j)) →
      (∀ Y ∈ U, ∀ j, sel Y j → AugmentedTranslationStopped P
        (augmentedPullback (FollowLabel.diagonalState (ℓ j) Y) (g j))) →
      Ordinary c B sel U t (budget P d₁) Λ d₁ d₂ →
      Estimate (vol B) sel U p (price C m n p P Λ d₁ d₂ γ) := by
  intro γ
  obtain ⟨t₀,hbox⟩ := anchor_box 4
  refine ⟨t₀,?_⟩
  intro t ht
  obtain ⟨A,b,l,hA,hu⟩ := ordinary 4 t le_rfl (by decide) p η hp hη hs (by omega)
  obtain ⟨hp1,hγ,_⟩ := physical_powers 4 p η hp hη hs
  obtain ⟨C,m,n,hC,hcost⟩ := double_cost t l b A p γ hA hp1 hγ
  refine ⟨C,m,n,hC,?_⟩
  intro P Λ d₁ d₂ hP hΛ hd hd' hd₂ hd₂' κ _ c B A' ℓ g sel U hB hf hstop hr
  have hPQ := budget_ge hP hd hd'
  have hQ := hP.trans hPQ
  have h0 : 0 < budget P d₁ := by linarith
  have hL : 0 ≤ 1+Real.log (budget P d₁)+Real.log d₁⁻¹ := zero_le_one.trans (lg_one hQ hd hd')
  obtain ⟨W,_,hw,hin⟩ := hbox P hP
  have hw' := hw.trans (ENNReal.ofReal_le_ofReal
    ((pow_le_pow_right₀ (by linarith : 1 ≤ P) ht).trans (pow_le_pow_left₀ (by linarith) hPQ _)))
  have ha := hu _ Λ d₁ d₂ hQ hΛ hd hd' hd₂ hd₂' c B sel U hB
    ⟨W,hw',fun Y hY j hj => hin (hf j) Y (hstop Y hY j hj)⟩ hr
  exact combine hp1 (by positivity) (by positivity) (fun j => abs_pos.mpr (hB j))
    ha ha (fun _ _ _ h => .inl h) (hcost P Λ d₁ d₂ hP hΛ hd hd' hd₂ hd₂')

#print axioms branch_moment
end PaperII.DChart
