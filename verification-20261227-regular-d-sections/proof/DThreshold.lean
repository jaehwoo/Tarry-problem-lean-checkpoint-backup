import DAtAnchor
import DReferenceScale

/-! A common parameter B dominates the conditioning factors. Large
and small ranges can be selected at the reference point before sampling. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.DChart

def stepSize (B H : ℝ) (r : Row) : ℝ := match r with
  | .mixed => H/B^24
  | .mixedR => H/B^13
  | _ => H/B^4

structure Span (B H a u : ℝ) : Prop where
  lo : H*|a| ≤ u
  hi : u ≤ B*(H*|a|)

structure StoppedPoint (B H : ℝ) (a : Gp) (v : Fin 3 → ℝ) : Prop where
  unit : a 3 = 1
  bound : ∀ i, |a i| ≤ B
  mixed : ∀ i, |v i| ≤ B
  shear : H*|a 0-v 0| ≤ B
  terminal : H*|a 5-v 1| ≤ B
  significant : 1 ≤ B*|a 0| ∨ 1 ≤ B*|a 5| ∨ 1 ≤ B*|v 2|

def Ready (P B H σ : ℝ) (n : ℕ) (a : Gp) (v : Fin 3 → ℝ) (r : Row) (u w : ℝ) : Prop :=
  let D := σ*stepSize B H r
  let z := selectField r D a v
  0 ≤ u ∧ 0 ≤ w ∧ u ≤ B^24*H ∧ w ≤ B^24*H ∧ r.regime (B^24) H u w ∧
  InitialBox (B^24) H u w (D • a) ∧ InitialGauge r (B^24) a ∧
  ReferenceSize r P ((26*n:ℕ):ℝ) H u w z ∧ Residual r.cert B⁻¹ z

end PaperII.DChart
