import MeshCapOrbit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Half-angle coordinates for the lifted angular variable in S645–671. -/
noncomputable section
namespace PaperI.PlanarPacket.Projected
variable {d : ℕ}

/-- The parameter `c` is the center of the chart in the lifted coordinate. -/
def angleChart (i : Fin d) (τ c : ℝ) (x : Fin d → ℝ) (j : Fin d) : ℝ :=
  if j = i then c + 2 * Real.arctan (τ * x i) / τ else x j

theorem angleChart_self (i : Fin d) (τ c : ℝ) (x : Fin d → ℝ) :
    angleChart i τ c x i = c + 2 * Real.arctan (τ * x i) / τ := if_pos rfl

theorem angleChart_ne {i j : Fin d} (h : j ≠ i) (τ c : ℝ) (x : Fin d → ℝ) :
    angleChart i τ c x j = x j := if_neg h

theorem angleChart_smooth (i : Fin d) (τ c : ℝ) : ContDiff ℝ 1 (angleChart i τ c) := by
  have proj (j : Fin d) : ContDiff ℝ 1 (fun x : Fin d → ℝ => x j) :=
    (ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ).contDiff
  refine contDiff_pi.mpr fun j => ?_
  by_cases h : j = i
  · subst j
    simp only [angleChart_self]
    exact (contDiff_const (c := c)).add (((contDiff_const (c := (2 : ℝ))).mul
      (Real.contDiff_arctan.comp ((contDiff_const (c := τ)).mul (proj i)))).div_const τ)
  · simp only [angleChart_ne h]
    exact proj j

#print axioms angleChart_smooth
end PaperI.PlanarPacket.Projected
