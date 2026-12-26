import MeshSelected

/-! II639. A block only needs a common fine shape, since selection separates
the centres across all radius classes. The extra option keeps the index total
even for an empty mesh. It has no members in the chosen coarse class. -/
noncomputable section
open PaperI PaperII.Adaptive PaperII.AdaptiveTail PaperII.DifferentialWeight
open PaperII.Regular PaperII.CubicLocalComparison MeasureTheory
open scoped Classical
namespace PaperII.CubicSum
variable {θ l u : ℝ} {X : Set PhysicalSpace}

def labelSides (g : Grid θ l u X) (i : g.Key) : Sides :=
  let e := i.2.2.1
  let h := fineShapeMesh_admissible g.L 1 θ i.2.1.val e.val e.property
  ⟨e.val, fineShapeMesh_pos g.L 1 θ i.2.1.val e.val g.hL e.property, h.1, h.2.1⟩

def labelPose (g : Grid θ l u X) (i : g.Key) : Pose :=
  ((g.label bump i).c, i.2.2.2.1)

theorem labelFrame (g : Grid θ l u X) (i : g.Key) (s : Sides)
    (hs : s.e = i.2.2.1.val) :
    physical s (labelPose g i) = (g.label bump i).B := by
  apply Subtype.ext
  change rotationMatrix i.2.2.2.1 * Matrix.diagonal s.e =
    rotationMatrix i.2.2.2.1 * Matrix.diagonal i.2.2.1.val
  rw [hs]

abbrev Groups (g : Grid θ l u X) (d : Fin 3 → ℝ) :=
  Option (FineShapeIndex g.L 1 θ d)

def fineBin (g : Grid θ l u X) (d : Fin 3 → ℝ) (i : g.Key) : Groups g d :=
  if h : i.2.2.1.val ∈ fineShapeMesh g.L 1 θ d then some ⟨i.2.2.1.val,h⟩ else none

theorem fineBin_eq (g : Grid θ l u X) {d : Fin 3 → ℝ} {i k : g.Key}
    (hi : i.2.1.val = d) (hk : k.2.1.val = d)
    (he : fineBin g d i = fineBin g d k) : i.2.2.1.val = k.2.2.1.val := by
  have h (m : g.Key) (hm : m.2.1.val = d) : m.2.2.1.val ∈ fineShapeMesh g.L 1 θ d := by
    rw [← hm]
    exact m.2.2.1.property
  rw [fineBin,dif_pos (h i hi),fineBin,dif_pos (h k hk)] at he
  exact congrArg Subtype.val (Option.some.inj he)

theorem groups_bound (g : Grid θ l u X) (d : Fin 3 → ℝ) (hθ : θ ≤ 1) :
    (Fintype.card (Groups g d) : ℝ) ≤ 513 * (θ^3)⁻¹ := by
  rw [Fintype.card_option, Nat.cast_add, Nat.cast_one]
  have h := fineShapeIndex_card_le g.L 1 θ d g.hθ hθ
  rw [div_eq_mul_inv] at h
  have hi : 1 ≤ (θ^3)⁻¹ := one_le_inv₀ (pow_pos g.hθ 3) |>.mpr (pow_le_one₀ g.hθ.le hθ)
  linarith

def regularAt (g : Grid θ l u X) (i : g.Key) (P : CoefficientSpace 3) (H D σ : ℝ) :=
  let j := g.label bump i
  let s := labelSides g i
  ∃ f : Jet, Realizes (PaperI.phase P) (frameOf j.c j.B) f ∧ ‖f.1‖ ≤ H ∧ ‖f.2‖ ≤ D ∧
    (Lower (PaperII.Regular.J s.e (shapeRatios s) f) σ ∨ Lower (higherJ (shapeRatios s) f) σ)

#print axioms labelFrame
#print axioms fineBin_eq
#print axioms groups_bound
