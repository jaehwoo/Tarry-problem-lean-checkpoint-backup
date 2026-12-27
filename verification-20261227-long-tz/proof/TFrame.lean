import TSigned

/-! A short portion of the actual half slot, still measured at the
original label. The entries a,c,d here are signed body rates. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (diagonalState RightMove common_left_minor moved_gram Rel)
namespace PaperII.FChart

structure RefRates where
  a : ℝ
  c : ℝ
  d : ℝ

def RefRates.u (p : RefRates) (H : ℝ) := H^2 * |p.d|
def RefRates.v (p : RefRates) (H : ℝ) := H * |p.c|
def RefRates.r (p : RefRates) (H : ℝ) := H * |p.a|
def RefRates.U (p : RefRates) (H : ℝ) := max 1 (p.u H)

def Portion (p : RefRates) (f : ℝ → Gp) (s w B ε : ℝ) : Prop :=
  ∃ (g : ℝ → Gp) (α χ d : ℝ → ℝ) (l : Gp),
    g 0 = 0 ∧ ‖l‖ ≤ B ∧
    ∀ t ∈ Set.Icc (0:ℝ) 4,
      HasDerivWithinAt g (originalUpperBodyVelocity (g t) ![w*α t,w*χ t,0,w*d t,0,w])
        (Set.Icc (0:ℝ) 4) t ∧
      Rel ε (α t) p.a ∧ Rel ε (χ t) p.c ∧ Rel ε (d t) p.d ∧
      g t 5 = w*t ∧ ∃ u : Gp, ‖u‖ ≤ B ∧
        f (s*t) = originalUpperAffineComp (originalUpperAffineComp l (g t)) u

def PathInput (H K B : ℝ) (p : RefRates) (σ : ℝ) (J : CoefficientSpace 4) : Prop :=
  ∃ f : ℝ → Gp, FTrace K H J σ f ∧
    ∀ s : ℝ, 0 < s → s*4 ≤ H/2 → 8*s*B^2 ≤ B⁻¹*H →
      Portion p f s (σ*s) B B⁻¹

end PaperII.FChart
