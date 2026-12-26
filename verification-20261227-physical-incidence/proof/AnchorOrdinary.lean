import AnchorMoment
import AnchorScale
import PaidFourResources
import RateSixTransfer

/-! II5149–5165. The bounded event needs no fixed-label hypothesis here.
Its box is supplied separately by the actual stopped state. Curve and
surface tails refer to the exact normalized coefficients of the same label. -/
noncomputable section
open PaperI PaperII.LowDegrees MeasureTheory Finset
open scoped Classical ENNReal
namespace PaperII.Anchors

variable {κ : Type} [Fintype κ] {k t : ℕ} {P Λ d₁ d₂ p η : ℝ}
    {c : κ → PhysicalSpace} {B : κ → Matrix (Fin 3) (Fin 3) ℝ}
    {sel : CoefficientSpace k → κ → Prop} {U : Set (CoefficientSpace k)}

def vol (B : κ → Matrix (Fin 3) (Fin 3) ℝ) (j : κ) := |(B j).det|

def Ordinary (c : κ → PhysicalSpace) (B : κ → Matrix (Fin 3) (Fin 3) ℝ)
    (sel : CoefficientSpace k → κ → Prop) (U : Set (CoefficientSpace k))
    (t : ℕ) (P Λ d₁ d₂ : ℝ) : Prop :=
  ∃ E : κ → Tag k t P d₂ → Set (CoefficientSpace k),
    (∀ j z, z ≠ .inl (.inl ()) → coefficientMeasure k (E j z) ≤
      ENNReal.ofReal (P^t * decay z)) ∧
    ∀ F ∈ U, ∃ (f : κ → ℕ) (z : ℕ → Tag k t P d₂),
      let J := univ.filter (sel F)
      (∀ j ∈ J, z (f j) ≠ .inl (.inl ()) → affineCoefficientMap k (c j) (B j) F ∈ E j (z (f j))) ∧
      (∀ i ∈ J.image f, ((J.filter (fun j => f j = i)).card : ℝ) ≤ P^t*Λ * size (z i)) ∧
      Resources (J.image f) (fun i => size (z i)) t k P d₁

theorem ordinary (k t : ℕ) (hk : 4 ≤ k) (hk' : k ≤ 13) (p η : ℝ)
    (hp : (chi k : ℝ)+3 < p) (hη : 0 < η)
    (hs : (1+η)*(p-1) < surfaceExponent k)
    (hr : 5 ≤ k → (1+η)*(p-1) < regularExponent k) :
    let q := (1+η)*(p-1)
    ∃ A : ℝ, ∃ b m : ℕ, 0 < A ∧
    ∀ (P Λ d₁ d₂ : ℝ), 2 ≤ P → 0 ≤ Λ → 0 < d₁ → d₁ ≤ 1 → 0 < d₂ → d₂ ≤ 1 →
    ∀ {κ : Type} [Fintype κ] (c : κ → PhysicalSpace) (B : κ → Matrix (Fin 3) (Fin 3) ℝ)
      (sel : CoefficientSpace k → κ → Prop) (U : Set (CoefficientSpace k)),
      (∀ j, (B j).det ≠ 0) →
      (∃ X, coefficientMeasure k X ≤ ENNReal.ofReal (P^t) ∧
        ∀ F ∈ U, ∀ j, sel F j → affineCoefficientMap k (c j) (B j) F ∈ X) →
      Ordinary c B sel U t P Λ d₁ d₂ →
      Dominated (vol B) sel U p
        ((P^t*Λ*(P^m*(1+Real.log P+Real.log d₁⁻¹)^m))^(p-1) *
          (P^t*(A*P^b*d₂^(-middleLoss k q)))) := by
  intro q
  obtain ⟨A,b,hA,hcost⟩ := costs k t hk hk' p η hp hη hs hr
  obtain ⟨m,hres⟩ := resource_bound k t η hη
  refine ⟨A,b,m,hA,?_⟩
  intro P Λ d₁ d₂ hP hΛ hd hd' hd₂ hd₂' κ _ c B sel U hB hbox h
  obtain ⟨X,hX,hin⟩ := hbox
  obtain ⟨E,ht,hg⟩ := h
  have hp1 : 1 < p := by linarith [Nat.cast_nonneg (α := ℝ) (chi k)]
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  have hL : 0 ≤ 1+Real.log P+Real.log d₁⁻¹ :=
    add_nonneg (add_nonneg zero_le_one (Real.log_nonneg hP1))
      (Real.log_nonneg ((one_le_inv₀ hd).mpr hd'))
  let Y (j : κ) (z : Tag k t P d₂) := if z = .inl (.inl ()) then X else E j z
  let event (j : κ) (z : Tag k t P d₂) := (affineCoefficientMap k (c j) (B j)) ⁻¹' Y j z
  refine unbanded hp1 (by positivity) (by positivity) (by positivity) (by positivity)
    (fun j => abs_pos.mpr (hB j)) size decay size_pos (fun z => (decay_pos z).le)
    event ?_ ?_ (hcost P d₂ hP1 hd₂ hd₂')
  · intro j z
    have hy : coefficientMeasure k (Y j z) ≤ ENNReal.ofReal (P^t * decay z) := by
      by_cases hz : z = .inl (.inl ())
      · subst z
        simpa [Y,decay] using hX
      · simpa only [Y,if_neg hz] using ht j z hz
    refine (RateSix.original_anchor k (c j) (B j) (hB j) _ hy).trans_eq ?_
    unfold vol
    congr 1
    ring
  · intro F hF
    obtain ⟨f,z,hj,hpck,hm⟩ := hg F hF
    refine ⟨f,z,?_,hpck,hres P d₁ _ _ hP hd hd' hm⟩
    intro j hmem
    change affineCoefficientMap k (c j) (B j) F ∈ Y j (z (f j))
    unfold Y
    split
    · exact hin F hF j (mem_filter.mp hmem).2
    · exact hj j hmem ‹_›

#print axioms ordinary
end PaperII.Anchors
