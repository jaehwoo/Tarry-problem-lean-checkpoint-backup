import SXVNetUnion
import DNetAnchor
import DNetMoment

/-! RQ coefficient events on the original labels of II1339–1360. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.SexticD
open scoped Classical
namespace PaperII.SVChart

variable {κ ρ : Type} {r N : ℕ} {K M W D : ℝ} {F : ∀ z : Five 6, Family z K M r N W}

def phasePart (A : Universal F D) (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (S : Set (CoefficientSpace 6)) (sub : CoefficientSpace 6 → κ → Prop)
    (j : κ) (n : ℕ) : Set (CoefficientSpace 6) :=
  {Y | Y ∈ S ∧ sub Y j ∧ Y ∈ FollowLabel.phases A q ℓ g j (some n)}

def rqPart (A : Universal F D) (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (S : Set (CoefficientSpace 6)) (sub : CoefficientSpace 6 → κ → Prop)
    (j : κ) (n : ℕ) : Set (CoefficientSpace 6) :=
  FollowLabel.representative (ℓ (q j)) (g j) '' phasePart A q ℓ g S sub j n

end PaperII.SVChart
