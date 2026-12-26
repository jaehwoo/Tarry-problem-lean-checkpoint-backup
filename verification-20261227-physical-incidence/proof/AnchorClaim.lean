import AnchorCritical
import AnchorOrdinary
import PaidFourPrice

/-! II5132–5170. The only geometry below is a cover by the ordinary
pieces and the optional positive critical bands. The latter are forced
to be empty outside degree six. The coefficient bound of the bounded
piece is taken from the actual selection. -/
noncomputable section
open PaperI PaperI.Incidence PaperII.LowDegrees MeasureTheory
open scoped Classical ENNReal
namespace PaperII.Anchors

def Geometry {κ : Type} [Fintype κ] {k : ℕ} (c : κ → PhysicalSpace)
    (B : κ → Matrix (Fin 3) (Fin 3) ℝ)
    (sel : CoefficientSpace k → κ → Prop) (U : Set (CoefficientSpace k))
    (t : ℕ) (P Λ d₁ d₂ : ℝ) : Prop :=
  ∃ a b : CoefficientSpace k → κ → Prop,
    (∀ F ∈ U, ∀ j, sel F j → a F j ∨ b F j) ∧
    (∀ F ∈ U, ∀ j, a F j → sel F j) ∧
    Ordinary c B a U t P Λ d₁ d₂ ∧
    Critical c B b U (P^t*Λ) (P^t*(1+Real.log P+Real.log d₁⁻¹)^t) (P^t)

theorem coefficient (k t : ℕ) (hk : 4 ≤ k) (hk' : k ≤ 13) (p η : ℝ)
    (hp : (chi k : ℝ)+3 < p) (hη : 0 < η)
    (hs : (1+η)*(p-1) < surfaceExponent k)
    (hr : 5 ≤ k → (1+η)*(p-1) < regularExponent k) :
    let γ := middleLoss k ((1+η)*(p-1))
    ∃ C : ℝ, ∃ m n : ℕ, 0 < C ∧
    ∀ (P Λ d₁ d₂ : ℝ), 2 ≤ P → 0 ≤ Λ → 0 < d₁ → d₁ ≤ 1 → 0 < d₂ → d₂ ≤ 1 →
    ∀ {κ : Type} [Fintype κ] (c : κ → PhysicalSpace) (B : κ → Matrix (Fin 3) (Fin 3) ℝ)
      (sel : CoefficientSpace k → κ → Prop) (U : Set (CoefficientSpace k)),
      MeasurableSet U → (∀ j, (B j).det ≠ 0) →
      (∃ X, coefficientMeasure k X ≤ ENNReal.ofReal (P^t) ∧
        ∀ F ∈ U, ∀ j, sel F j → affineCoefficientMap k (c j) (B j) F ∈ X) →
      Geometry c B sel U t P Λ d₁ d₂ →
      ∀ sub : CoefficientSpace k → κ → Prop, (∀ F ∈ U, ∀ j, sub F j → sel F j) →
        Estimate (vol B) sub U p (price C m n p P Λ d₁ d₂ γ) := by
  intro γ
  obtain ⟨A,r,l,hA,hu⟩ := ordinary k t hk hk' p η hp hη hs hr
  obtain ⟨hp1,hγ,_⟩ := physical_powers k p η hp hη hs
  have hz := rate_pos hp1 hs
  obtain ⟨C,m,n,hC,hcost⟩ := combined_price t l r A _ p γ hA hz hp1 hγ
  refine ⟨C,m,n,hC,?_⟩
  intro P Λ d₁ d₂ hP hΛ hd hd' hd₂ hd₂' κ _ c B sel U hU hB hbox hgeom sub hsub
  obtain ⟨a,b,hcov,hinc,ho,hc⟩ := hgeom
  obtain ⟨X,hX,hbox⟩ := hbox
  have hP0 : 0 < P := by linarith
  have hL : 0 ≤ 1+Real.log P+Real.log d₁⁻¹ :=
    add_nonneg (add_nonneg zero_le_one (Real.log_nonneg (by linarith)))
      (Real.log_nonneg ((one_le_inv₀ hd).mpr hd'))
  have ha := hu P Λ d₁ d₂ hP hΛ hd hd' hd₂ hd₂' c B a U hB
    ⟨X,hX,fun F hF j hj => hbox F hF j (hinc F hF j hj)⟩ ho
  have hb := critical hp1 hη hs hU (by positivity) (by positivity) (by positivity) hB hc
  exact combine hp1 (by positivity) (by positivity) (fun j => abs_pos.mpr (hB j))
    ha hb (fun F hF j hj => hcov F hF j (hsub F hF j hj))
    (hcost P Λ d₁ d₂ hP hΛ hd hd' hd₂ hd₂')

#print axioms coefficient
end PaperII.Anchors
