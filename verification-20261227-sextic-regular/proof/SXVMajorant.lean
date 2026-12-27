import SXVHeight

/-! II1285–1301 and II1407. Apply the ordinary estimate to the regular d-chart
selection only. The short levels use the original stopped window. -/
noncomputable section
open PaperI PaperI.Incidence PaperI.OriginalNets PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors MeasureTheory
open scoped Classical ENNReal
open PaperII.Quartic (budget budget_ge lg lg_one double_cost)
namespace PaperII.SVChart

theorem branch_majorant (p η : ℝ)
    (hp : (chi 6 : ℝ)+3 < p) (hη : 0 < η)
    (hs : (1+η)*(p-1) < 148) :
    let γ := middleLoss 6 ((1+η)*(p-1))
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → ∃ C : ℝ, ∃ m n : ℕ, 0 < C ∧
    ∀ (P Λ d₁ d₂ : ℝ), 2 ≤ P → 0 ≤ Λ → 0 < d₁ → d₁ ≤ 1 → 0 < d₂ → d₂ ≤ 1 →
    ∀ {κ : Type} [Fintype κ] (c : κ → PhysicalSpace) (B A : κ → Matrix (Fin 3) (Fin 3) ℝ)
      (ℓ : κ → Fin 3 → ℝ) (g : κ → Gp) (sel : CoefficientSpace 6 → κ → Prop)
      (U : Set (CoefficientSpace 6)),
      (∀ j, (B j).det ≠ 0) → (∀ j, IncFrame.Data (ℓ j) (c j) (B j) (g j) (A j)) →
      (∀ Y ∈ U, ∀ j, sel Y j → AugmentedTranslationStopped P
        (augmentedPullback (FollowLabel.diagonalState (ℓ j) Y) (g j))) →
      Levels c B sel U t (budget P d₁) Λ d₁ →
      Dominated (vol B) sel U p (price C m n p P Λ d₁ d₂ γ) := by
  intro γ
  obtain ⟨t₀,hbox⟩ := anchor_box 6
  refine ⟨t₀,?_⟩
  intro t ht
  obtain ⟨A,b,l,hA,hu⟩ := sextic_levels t p η hp hη hs
  obtain ⟨hp1,hγ,_⟩ := sextic_powers p η hp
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
  have ha := hu _ Λ d₁ d₂ hQ hΛ hd hd' c B sel U hB
    ⟨W,hw',fun Y hY j hj => hin (hf j) Y (hstop Y hY j hj)⟩ hr
  have hprice := hcost P Λ d₁ d₂ hP hΛ hd hd' hd₂ hd₂'
  dsimp only at hprice
  refine DChart.dom_mono (fun _ => abs_nonneg _) (le_trans ?_ hprice) ha
  have hn : 0 ≤ lg (budget P d₁) d₁ := hL
  have hx : 0 ≤ ((budget P d₁)^t*Λ*((budget P d₁)^l*lg (budget P d₁) d₁^l))^(p-1) *
      ((budget P d₁)^t*(A*(budget P d₁)^b*d₂^(-γ))) := by positivity
  exact (le_add_of_nonneg_right hx).trans
    (le_mul_of_one_le_left (add_nonneg hx hx) (Real.one_le_rpow (by norm_num) (by linarith)))

#print axioms branch_majorant
end PaperII.SVChart
