import PaperILean.OriginalNullModelBoxGeometry

/-! General analytic inputs of I897. These interfaces involve arbitrary
holomorphic functions and scalar discs. No model data occur in either. -/

noncomputable section
namespace PaperI
open Set Metric

def scalarImplicitDomain (R ρ : ℝ) : Set ((ℂ × ℂ) × ℂ) :=
  ball 0 R ×ˢ ball 0 ρ

def PublishedQuantitativeHolomorphicImplicitFunction : Prop :=
  ∀ (Q : (ℂ × ℂ) × ℂ → ℂ) (a : ℂ) (R ρ : ℝ),
    a ≠ 0 → 0 < R → 0 < ρ → AnalyticOnNhd ℂ Q (scalarImplicitDomain R (ρ+1)) →
    (∀ p ∈ ball (0 : ℂ × ℂ) R, ∀ w ∈ closedBall (0 : ℂ) ρ,
      ‖deriv (fun u => Q (p,u)) w-a‖ ≤ ‖a‖/2) →
    (∀ p ∈ ball (0 : ℂ × ℂ) R, ‖Q (p,0)‖ ≤ ‖a‖*ρ/4) →
    ∃ f : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ f (ball 0 R) ∧
      ∀ p ∈ ball (0 : ℂ × ℂ) R,
        ‖f p‖ ≤ 2*‖Q (p,0)‖/‖a‖ ∧ ‖f p‖ < ρ ∧ Q (p,f p) = 0 ∧
          (∀ w : ℂ, ‖w‖ ≤ ρ → Q (p,w) = 0 → w = f p)

def PublishedPolydiscCauchyEstimates : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : ℂ × ℂ → ℂ) (R S A : ℝ),
    0 < S → S+1 ≤ R → 0 ≤ A → AnalyticOnNhd ℂ f (ball 0 R) →
    (∀ p ∈ ball (0 : ℂ × ℂ) R, ‖f p‖ ≤ A) →
    ∀ n ≤ N, ∀ p ∈ ball (0 : ℂ × ℂ) S, ‖iteratedFDeriv ℂ n f p‖ ≤ C*A

end PaperI
