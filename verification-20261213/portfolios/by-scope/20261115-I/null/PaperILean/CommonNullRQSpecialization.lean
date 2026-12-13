import PaperILean.CommonNullWholeAssignment
import PaperILean.CommonNullRQWindow

/-! The absolute argument of the common logarithm is obtained from the
actual original RQ physical coordinates and their normalized frames. -/

namespace PaperI.CommonNullAssignment

open Set Matrix MeasureTheory
open PaperI.BoundedCharacteristic
open PaperII.QuarticConnection (tangentFrame)

noncomputable section

theorem original_null_rq_window {k : ℕ} {σ : Type} (F : OriginalNullFamily k σ)
    {P d₁ : ℝ} {D : Fin 3 → ℝ} {physPow qPow : ℕ}
    (hP : 2≤P) (hD₁ : 0<d₁) (hD₂ : d₁≤1)
    (hDiag : ∀ i,0<D i) (hInv : ∀ i,(D i)⁻¹≤2*d₁⁻¹)
    (hFrame : ∀ p q,q∈F.E p → ∃ g r : Fin 6 → ℝ,
      (∀ i j,|(diagonal D*originalUpperLinearMatrix g) i j|≤P^physPow) ∧
      (∀ i,|(diagonal D *ᵥ (![g 2,g 4,g 5] : Fin 3 → ℝ)) i|≤P^physPow) ∧
      (∀ j,|r j|≤P^qPow) ∧
      originalUpperAffineComp g r=tangentFrame (F.root p) (F.slope p) q) :
    let k := physPow+qPow+5
    let T := P^k*d₁⁻¹
    2≤T ∧ (∀ p q,q∈F.E p → |q.1|+|q.2|+|F.slope p q|≤T) ∧
    T≤P^k*d₁⁻¹ ∧ Real.log T≤(k+1 : ℝ)*(1+Real.log P+Real.log d₁⁻¹) := by
  intro k T
  have hP₁ : 1≤P := by linarith
  have hi : 1≤d₁⁻¹ := (one_le_inv₀ hD₁).mpr hD₂
  have hPow : P≤P^k := by
    calc
      P = P^1 := (pow_one _).symm
      _ ≤ P^k := pow_le_pow_right₀ hP₁ (by dsimp [k]; omega)
  have hT : 2≤T := (hP.trans hPow).trans (le_mul_of_one_le_right (by positivity) hi)
  refine ⟨hT,?_,le_rfl,rq_window_log_bound hP hT hi le_rfl⟩
  intro p q hq
  obtain ⟨g,r,hM,hC,hr,hEq⟩ := hFrame p q hq
  have h := (actual_rq_physical_coordinate_window hP hD₁ hD₂ hDiag hInv hM hC hr).2.2.1
  rw [hEq] at h
  exact h

structure OriginalNullRQInput {k : ℕ} {σ : Type} (F : OriginalNullFamily k σ)
    (P d₁ : ℝ) (D : Fin 3 → ℝ) (physPow qPow : ℕ) : Prop where
  d1_pos : 0<d₁
  d1_le : d₁≤1
  diag_pos : ∀ i,0<D i
  diag_inverse : ∀ i,(D i)⁻¹≤2*d₁⁻¹
  physical : ∀ p q,q∈F.E p → ∃ g r : Fin 6 → ℝ,
    (∀ i j,|(diagonal D*originalUpperLinearMatrix g) i j|≤P^physPow) ∧
    (∀ i,|(diagonal D *ᵥ (![g 2,g 4,g 5] : Fin 3 → ℝ)) i|≤P^physPow) ∧
    (∀ j,|r j|≤P^qPow) ∧
    originalUpperAffineComp g r=tangentFrame (F.root p) (F.slope p) q

def OriginalNullRQInput.model {k : ℕ} {σ ι : Type} [DecidableEq ι] {F : OriginalNullFamily k σ}
    {P δ M Λ U B d₁ : ℝ} {D : Fin 3 → ℝ} {physPow qPow : ℕ}
    {ratePow compPow Cf normPow rPow aPow fPow packPow : ℕ}
    {labels : Finset ι} {rep : (NullScalarParameters k σ → ℝ) → ι → Plane} {fixed : ι → Fin 6 → ℝ}
    (R : OriginalNullRQInput F P d₁ D physPow qPow) (hP : 2≤P)
    (X : OriginalNullCoreInput F P δ M Λ U B ratePow compPow Cf normPow rPow aPow fPow packPow labels rep fixed) :
    OriginalNullModelInput F P δ M (P^(physPow+qPow+5)*d₁⁻¹) Λ U B ratePow compPow Cf normPow rPow aPow fPow
      packPow labels rep fixed :=
  ⟨X,(original_null_rq_window F hP R.d1_pos R.d1_le R.diag_pos R.diag_inverse R.physical).2.1⟩

theorem original_common_null_assignment_from_rq
    (hDD : PublishedEquispacedDividedDifferenceMeanValue) (hQQE : PublishedQuantitativeRealQE)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hNash : PublishedOneVariableNashRegularity) (hPiece : PublishedPiecewiseNashExtensions)
    {k : ℕ} (hk : 1≤k) {σ ι : Type} [Fintype σ] [DecidableEq ι]
    (F : OriginalNullFamily k σ)
    (N K mPow scalePow ratePow widthPow sizePow physPow qPow compPow Cf normPow rPow aPow fPow packPow : ℕ)
    (C₀ cutPow : ℝ) (hC₀ : 0≤C₀) :
    ∃ e : ℕ, ∀ {P m τ M δ d₁ c CP cR Λ U B : ℝ} {D : Fin 3 → ℝ},
      (Q : OriginalNullLocalScaleInput P m τ M δ c CP cR C₀ cutPow K mPow scalePow ratePow widthPow sizePow) →
      (R : OriginalNullRQInput F P d₁ D physPow qPow) →
      ∀ (labels : Finset ι) (rep : (NullScalarParameters k σ → ℝ) → ι → Plane) (fixed : ι → Fin 6 → ℝ)
      (X : OriginalNullCoreInput F P δ M Λ U B ratePow compPow Cf normPow rPow aPow fPow packPow labels rep fixed),
      let coordPow := physPow+qPow+5
      let T := P^coordPow*d₁⁻¹
      Nonempty (OriginalCommonNullAssignment F P δ M T Λ U B d₁ N e ratePow compPow Cf normPow rPow aPow fPow packPow coordPow
        labels rep fixed (R.model Q.P_ge X)) := by
  obtain ⟨e,h⟩ := original_common_null_assignment hDD hQQE hCell hHardt hQE hNash hPiece hk (ι:=ι) F
    N K mPow scalePow ratePow widthPow sizePow (physPow+qPow+5) compPow Cf normPow rPow aPow fPow packPow C₀ cutPow hC₀
  refine ⟨e,?_⟩
  intro P m τ M δ d₁ c CP cR Λ U B D Q R labels rep fixed X coordPow T
  have hT := (original_null_rq_window F Q.P_ge R.d1_pos R.d1_le R.diag_pos R.diag_inverse R.physical).1
  exact h ⟨Q,hT,R.d1_pos,R.d1_le,le_rfl⟩ labels rep fixed (R.model Q.P_ge X)

/-- Passing from the fixed joint family to original coefficient space
uses the measurable original normalization parameters. -/
theorem original_common_assignment_coefficients_borel {k : ℕ} {σ ι : Type} [DecidableEq ι]
    {F : OriginalNullFamily k σ} {P δ M T Λ U B d₁ : ℝ}
    {N e ratePow compPow Cf normPow rPow aPow fPow packPow coordPow : ℕ}
    {labels : Finset ι} {rep : (NullScalarParameters k σ → ℝ) → ι → Plane} {fixed : ι → Fin 6 → ℝ}
    {X : OriginalNullModelInput F P δ M T Λ U B ratePow compPow Cf normPow rPow aPow fPow packPow labels rep fixed}
    (R : OriginalCommonNullAssignment F P δ M T Λ U B d₁ N e ratePow compPow Cf normPow rPow aPow fPow packPow coordPow
      labels rep fixed X)
    {params : CoefficientSpace k → σ → ℝ} (hParams : Measurable params) :
    let phase (q : CoefficientSpace k) := Sum.elim q (params q)
    (∀ i j, MeasurableSet {q | i∈R.piece (phase q) j}) ∧
    (∀ j r, MeasurableSet {q | R.route j (phase q)=r}) ∧
    (∀ j,Measurable (fun q => R.tag j (phase q))) := by
  intro phase
  have hPhase : Measurable phase := by
    apply measurable_pi_lambda
    rintro (i | i)
    · exact measurable_pi_apply i
    · exact (measurable_pi_apply i).comp hParams
  exact ⟨fun i j => hPhase (R.membership_borel i j), fun j r => hPhase (R.route_borel j r),
    fun j => (R.tag_borel j).comp hPhase⟩

end

end PaperI.CommonNullAssignment
