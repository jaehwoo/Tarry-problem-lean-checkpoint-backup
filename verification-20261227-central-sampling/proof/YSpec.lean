import ACentralCriteria
import AYPortion
noncomputable section
open Set PaperI PaperI.OriginalNets
open PaperII.DChart (Rel diagonalState RightMove)
open PaperII.AChart (Model AxisBounds)
open PaperII.AChart.Triangular
namespace PaperII.YChart

def Sampling (k : Model → ℕ) (a n : ℕ) : Prop :=
  ∀ P β : ℝ, 2 ≤ P → (n:ℝ) ≤ β →
  ∀ (m : Model) (h₁ u₁ v₁ w₁ B E x y z Δ : ℝ),
    0 < h₁ → 0 < u₁ → 0 < v₁ → 0 < w₁ → 1 ≤ B → 0 < E →
    AxisBounds B (m.first h₁ u₁ w₁) x → AxisBounds B (m.middle h₁ u₁ w₁) y →
    AxisBounds B (m.third h₁ v₁ w₁) z → Δ*2^42*B^190 ≤ m.gain h₁ u₁ v₁ w₁ →
    ∀ {H U V W K : ℝ} {J : CoefficientSpace 4} {p : Gp} {f : ℝ → Gp}
      {s σ R δ q : ℝ} {i : Fin 6},
    let ε := (P^(k m))⁻¹
    YTrace K H J σ f → Portion p f s (σ*s) R δ →
    0 < s → s*4 ≤ H/2 → 8 ≤ R → R ≤ P^a →
    1 ≤ H → 1 ≤ U → 1 ≤ V → 1 ≤ W →
    H*|p 0| ≤ U → |p 1| ≤ R → H*|p 3| ≤ V → H*|p 5| ≤ W →
    0 ≤ δ → δ ≤ ε/2^24 →
    ((i = 4 ∧ q = σ*s*(1+f 0 3*p 5) ∧ |p 5| ≤ 1/4 ∧ |σ*s| * |p 3| * |p 5| ≤ ε/2^24) ∨
     (i = 3 ∧ q = σ*s*p 3 ∧ p 3 ≠ 0)) →
    (∀ r : ℝ → Gp, (∀ t ∈ Icc (0:ℝ) 4, ∀ j, Rel δ (r t j) (p j)) →
      RateWindow m ε E (fun t => diagonalState (inverseAxes x y z)
        (centralRate (σ*s) (r t 0) (r t 1) (r t 3) (r t 5)))) →
    ∃ h : Tuple (m.m-1), Window K J h ∧ Alternative 4 P Δ β h ∧ h 0 = 0 ∧
      ∀ j : Fin (m.m-1), Inside H U V W (R^10) (h j.succ) ∧
        |h j.succ i - q*((j.val:ℝ)+1)| ≤ 1/2

end PaperII.YChart
