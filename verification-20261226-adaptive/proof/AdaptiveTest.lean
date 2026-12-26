import WeightedEstimate

/-! Paper II 586–593. Projected ellipsoids do not give a continuous choice
of ordered singular vectors. Local minimizing representatives suffice for
continuity of the cubic norm and the adaptive radius. -/
open PaperI PaperII.DifferentialWeight
open scoped Matrix.L2OpNorm
noncomputable section
namespace PaperII.Adaptive

def minimizingNorm (lam : ℝ) (hlam : 0 < lam) (n : ℕ)
    (p : CoefficientSpace 3 × PhysicalSpace) : ℝ :=
  jetTensorHSNorm p.1 p.2 (minimizingFrame p.1 p.2 lam hlam).val n

theorem minimizingNorm_eq (lam : ℝ) (hlam : 0 < lam) (n : ℕ)
    (p : CoefficientSpace 3 × PhysicalSpace) (B : PositiveFrame)
    (h : ∀ D : PositiveFrame, FrameEnergy p.1 p.2 lam B.val ≤ FrameEnergy p.1 p.2 lam D.val) :
    minimizingNorm lam hlam n p = jetTensorHSNorm p.1 p.2 B.val n := by
  have he := minimizingGram_eq_of_minimum p.1 p.2 lam hlam B h
  obtain ⟨Q,hQ,_,e⟩ := (same_gram_iff_right_specialOrthogonal
    (minimizingFrame p.1 p.2 lam hlam) B).mp (congrArg Subtype.val he)
  rw [e, jetTensorHSNorm_right_orthogonal _ _ _ _ hQ]
  rfl

def radius (lam : ℝ) (hlam : 0 < lam) (η b : ℝ)
    (P : CoefficientSpace 3) (c : PhysicalSpace) :=
  b * Real.sqrt lam / (η + minimizingNorm lam hlam 3 (P,c))

/-- The two tests at II589–590. No choice of singular vectors occurs here. -/
def passes (lam : ℝ) (hlam : 0 < lam) (η b δ D : ℝ) (j : Label) (P : CoefficientSpace 3) :=
  FrameSelectionTest δ (minimizingFrame P j.c lam hlam) j.B ∧
  D⁻¹ * radius lam hlam η b P j.c ≤ j.ρ ∧ j.ρ ≤ D * radius lam hlam η b P j.c

#print axioms minimizingNorm_eq
end PaperII.Adaptive
