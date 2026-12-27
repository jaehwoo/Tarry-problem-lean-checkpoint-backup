import ABody
import TFrame

/-! The three varying body rates in the order D, Ty, Tz. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
namespace PaperII.AChart

structure RefRates where
  d : ℝ
  e : ℝ
  f : ℝ

def RefRates.u (p : RefRates) (H : ℝ) := H * |p.d|
def RefRates.w (p : RefRates) (H : ℝ) := H * |p.f|
def RefRates.U (p : RefRates) (H : ℝ) := max 1 (p.u H)
def RefRates.W (p : RefRates) (H : ℝ) := max 1 (p.w H)
def Valid (B : ℝ) (p : RefRates) :=
  |p.d| ≤ B ∧ |p.e| ≤ B ∧ |p.f| ≤ B ∧ 1 ≤ B * |p.e|

def Portion (p : RefRates) (f : ℝ → Gp) (s w B ε : ℝ) : Prop :=
  ∃ (g : ℝ → Gp) (d e a : ℝ → ℝ) (l : Gp),
    g 0 = 0 ∧ ‖l‖ ≤ B ∧
    ∀ t ∈ Set.Icc (0:ℝ) 4,
      HasDerivWithinAt g (originalUpperBodyVelocity (g t) ![w,0,0,w*d t,w*e t,w*a t])
        (Set.Icc (0:ℝ) 4) t ∧
      Rel ε (d t) p.d ∧ Rel ε (e t) p.e ∧ Rel ε (a t) p.f ∧
      g t 0 = w*t ∧ ∃ u : Gp, ‖u‖ ≤ B ∧
        f (s*t) = originalUpperAffineComp (originalUpperAffineComp l (g t)) u

def PathInput (H K B : ℝ) (p : RefRates) (σ : ℝ) (J : CoefficientSpace 4) : Prop :=
  ∃ f : ℝ → Gp, ATrace K H J σ f ∧
    ∀ s : ℝ, 0 < s → s*4 ≤ H/2 → 8*s*B^2 ≤ B⁻¹*H →
      Portion p f s (σ*s) B B⁻¹
end PaperII.AChart

