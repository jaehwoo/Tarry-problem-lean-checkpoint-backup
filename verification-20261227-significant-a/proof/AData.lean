import DSampleLink

/-! Supplement 820–852 and 914–965. Literal rows in the printed order.
The affine coefficient formula and input ordering are shared with Paper I. -/
open scoped BigOperators
namespace PaperII.AChart
open PaperI PaperI.IntegerRows
open PaperII.DChart (inputIndex inputEquiv inputEquiv_apply treeEntry treeEntry_eq rationalEntry
  source_entry_eq_pullback rationalEntry_cast_entry abs_det_cast_of_rational atZeroInt scaled_int_det)

inductive Model | Pa | Ce | Me | Le | Md | Cd
  deriving DecidableEq, Fintype

def sampleCount : Model → ℕ
  | .Ce => 3
  | _ => 4

section Rows
local instance : DecidableEq (MonomialIndex 4) := by
  unfold MonomialIndex
  infer_instance

def literalRows : (m : Model) → Fin 34 → Fin (sampleCount m) × MonomialIndex 4
  | .Pa => ![(⟨0,by decide⟩, inputIndex 0),
    (⟨0,by decide⟩, inputIndex 3),
    (⟨0,by decide⟩, inputIndex 9),
    (⟨0,by decide⟩, inputIndex 19),
    (⟨0,by decide⟩, inputIndex 1),
    (⟨0,by decide⟩, inputIndex 4),
    (⟨0,by decide⟩, inputIndex 10),
    (⟨0,by decide⟩, inputIndex 5),
    (⟨0,by decide⟩, inputIndex 11),
    (⟨0,by decide⟩, inputIndex 21),
    (⟨0,by decide⟩, inputIndex 2),
    (⟨0,by decide⟩, inputIndex 12),
    (⟨0,by decide⟩, inputIndex 23),
    (⟨1,by decide⟩, inputIndex 0),
    (⟨1,by decide⟩, inputIndex 3),
    (⟨1,by decide⟩, inputIndex 9),
    (⟨1,by decide⟩, inputIndex 1),
    (⟨1,by decide⟩, inputIndex 4),
    (⟨1,by decide⟩, inputIndex 5),
    (⟨1,by decide⟩, inputIndex 11),
    (⟨1,by decide⟩, inputIndex 2),
    (⟨2,by decide⟩, inputIndex 0),
    (⟨2,by decide⟩, inputIndex 3),
    (⟨2,by decide⟩, inputIndex 9),
    (⟨2,by decide⟩, inputIndex 1),
    (⟨2,by decide⟩, inputIndex 4),
    (⟨2,by decide⟩, inputIndex 5),
    (⟨2,by decide⟩, inputIndex 11),
    (⟨2,by decide⟩, inputIndex 2),
    (⟨3,by decide⟩, inputIndex 0),
    (⟨3,by decide⟩, inputIndex 3),
    (⟨3,by decide⟩, inputIndex 1),
    (⟨3,by decide⟩, inputIndex 5),
    (⟨3,by decide⟩, inputIndex 2)]
  | .Ce => ![(⟨0,by decide⟩, inputIndex 0),
    (⟨0,by decide⟩, inputIndex 3),
    (⟨0,by decide⟩, inputIndex 1),
    (⟨0,by decide⟩, inputIndex 9),
    (⟨0,by decide⟩, inputIndex 4),
    (⟨0,by decide⟩, inputIndex 2),
    (⟨0,by decide⟩, inputIndex 19),
    (⟨0,by decide⟩, inputIndex 10),
    (⟨0,by decide⟩, inputIndex 5),
    (⟨0,by decide⟩, inputIndex 6),
    (⟨0,by decide⟩, inputIndex 20),
    (⟨0,by decide⟩, inputIndex 11),
    (⟨0,by decide⟩, inputIndex 21),
    (⟨1,by decide⟩, inputIndex 0),
    (⟨1,by decide⟩, inputIndex 3),
    (⟨1,by decide⟩, inputIndex 1),
    (⟨1,by decide⟩, inputIndex 9),
    (⟨1,by decide⟩, inputIndex 4),
    (⟨1,by decide⟩, inputIndex 2),
    (⟨1,by decide⟩, inputIndex 19),
    (⟨1,by decide⟩, inputIndex 10),
    (⟨1,by decide⟩, inputIndex 5),
    (⟨1,by decide⟩, inputIndex 6),
    (⟨1,by decide⟩, inputIndex 20),
    (⟨2,by decide⟩, inputIndex 0),
    (⟨2,by decide⟩, inputIndex 3),
    (⟨2,by decide⟩, inputIndex 1),
    (⟨2,by decide⟩, inputIndex 9),
    (⟨2,by decide⟩, inputIndex 4),
    (⟨2,by decide⟩, inputIndex 2),
    (⟨2,by decide⟩, inputIndex 19),
    (⟨2,by decide⟩, inputIndex 10),
    (⟨2,by decide⟩, inputIndex 5),
    (⟨2,by decide⟩, inputIndex 6)]
  | .Me => ![(⟨0,by decide⟩, inputIndex 0),
    (⟨0,by decide⟩, inputIndex 1),
    (⟨0,by decide⟩, inputIndex 3),
    (⟨0,by decide⟩, inputIndex 4),
    (⟨0,by decide⟩, inputIndex 2),
    (⟨0,by decide⟩, inputIndex 9),
    (⟨0,by decide⟩, inputIndex 10),
    (⟨0,by decide⟩, inputIndex 6),
    (⟨0,by decide⟩, inputIndex 19),
    (⟨0,by decide⟩, inputIndex 20),
    (⟨0,by decide⟩, inputIndex 21),
    (⟨0,by decide⟩, inputIndex 13),
    (⟨0,by decide⟩, inputIndex 24),
    (⟨1,by decide⟩, inputIndex 0),
    (⟨1,by decide⟩, inputIndex 1),
    (⟨1,by decide⟩, inputIndex 3),
    (⟨1,by decide⟩, inputIndex 4),
    (⟨1,by decide⟩, inputIndex 9),
    (⟨1,by decide⟩, inputIndex 10),
    (⟨1,by decide⟩, inputIndex 19),
    (⟨1,by decide⟩, inputIndex 20),
    (⟨2,by decide⟩, inputIndex 0),
    (⟨2,by decide⟩, inputIndex 1),
    (⟨2,by decide⟩, inputIndex 3),
    (⟨2,by decide⟩, inputIndex 4),
    (⟨2,by decide⟩, inputIndex 9),
    (⟨2,by decide⟩, inputIndex 10),
    (⟨2,by decide⟩, inputIndex 19),
    (⟨2,by decide⟩, inputIndex 20),
    (⟨3,by decide⟩, inputIndex 0),
    (⟨3,by decide⟩, inputIndex 1),
    (⟨3,by decide⟩, inputIndex 3),
    (⟨3,by decide⟩, inputIndex 9),
    (⟨3,by decide⟩, inputIndex 19)]
  | .Le => ![(⟨0,by decide⟩, inputIndex 0),
    (⟨0,by decide⟩, inputIndex 3),
    (⟨0,by decide⟩, inputIndex 9),
    (⟨0,by decide⟩, inputIndex 19),
    (⟨0,by decide⟩, inputIndex 1),
    (⟨0,by decide⟩, inputIndex 4),
    (⟨0,by decide⟩, inputIndex 10),
    (⟨0,by decide⟩, inputIndex 2),
    (⟨0,by decide⟩, inputIndex 6),
    (⟨0,by decide⟩, inputIndex 13),
    (⟨0,by decide⟩, inputIndex 5),
    (⟨0,by decide⟩, inputIndex 7),
    (⟨0,by decide⟩, inputIndex 8),
    (⟨1,by decide⟩, inputIndex 0),
    (⟨1,by decide⟩, inputIndex 3),
    (⟨1,by decide⟩, inputIndex 9),
    (⟨1,by decide⟩, inputIndex 19),
    (⟨1,by decide⟩, inputIndex 1),
    (⟨1,by decide⟩, inputIndex 4),
    (⟨1,by decide⟩, inputIndex 2),
    (⟨1,by decide⟩, inputIndex 6),
    (⟨2,by decide⟩, inputIndex 0),
    (⟨2,by decide⟩, inputIndex 3),
    (⟨2,by decide⟩, inputIndex 9),
    (⟨2,by decide⟩, inputIndex 19),
    (⟨2,by decide⟩, inputIndex 1),
    (⟨2,by decide⟩, inputIndex 4),
    (⟨2,by decide⟩, inputIndex 2),
    (⟨2,by decide⟩, inputIndex 6),
    (⟨3,by decide⟩, inputIndex 0),
    (⟨3,by decide⟩, inputIndex 3),
    (⟨3,by decide⟩, inputIndex 9),
    (⟨3,by decide⟩, inputIndex 1),
    (⟨3,by decide⟩, inputIndex 2)]
  | .Md => ![(⟨0,by decide⟩, inputIndex 0),
    (⟨0,by decide⟩, inputIndex 3),
    (⟨0,by decide⟩, inputIndex 9),
    (⟨0,by decide⟩, inputIndex 19),
    (⟨0,by decide⟩, inputIndex 2),
    (⟨0,by decide⟩, inputIndex 1),
    (⟨0,by decide⟩, inputIndex 6),
    (⟨0,by decide⟩, inputIndex 4),
    (⟨0,by decide⟩, inputIndex 10),
    (⟨0,by decide⟩, inputIndex 5),
    (⟨1,by decide⟩, inputIndex 0),
    (⟨1,by decide⟩, inputIndex 3),
    (⟨1,by decide⟩, inputIndex 9),
    (⟨1,by decide⟩, inputIndex 19),
    (⟨1,by decide⟩, inputIndex 2),
    (⟨1,by decide⟩, inputIndex 1),
    (⟨1,by decide⟩, inputIndex 6),
    (⟨1,by decide⟩, inputIndex 4),
    (⟨2,by decide⟩, inputIndex 0),
    (⟨2,by decide⟩, inputIndex 3),
    (⟨2,by decide⟩, inputIndex 9),
    (⟨2,by decide⟩, inputIndex 19),
    (⟨2,by decide⟩, inputIndex 2),
    (⟨2,by decide⟩, inputIndex 1),
    (⟨2,by decide⟩, inputIndex 6),
    (⟨2,by decide⟩, inputIndex 4),
    (⟨3,by decide⟩, inputIndex 0),
    (⟨3,by decide⟩, inputIndex 3),
    (⟨3,by decide⟩, inputIndex 9),
    (⟨3,by decide⟩, inputIndex 19),
    (⟨3,by decide⟩, inputIndex 2),
    (⟨3,by decide⟩, inputIndex 1),
    (⟨3,by decide⟩, inputIndex 6),
    (⟨3,by decide⟩, inputIndex 4)]
  | .Cd => ![(⟨0,by decide⟩, inputIndex 0),
    (⟨0,by decide⟩, inputIndex 3),
    (⟨0,by decide⟩, inputIndex 9),
    (⟨0,by decide⟩, inputIndex 19),
    (⟨0,by decide⟩, inputIndex 2),
    (⟨0,by decide⟩, inputIndex 1),
    (⟨0,by decide⟩, inputIndex 6),
    (⟨0,by decide⟩, inputIndex 4),
    (⟨0,by decide⟩, inputIndex 13),
    (⟨0,by decide⟩, inputIndex 24),
    (⟨1,by decide⟩, inputIndex 0),
    (⟨1,by decide⟩, inputIndex 3),
    (⟨1,by decide⟩, inputIndex 9),
    (⟨1,by decide⟩, inputIndex 19),
    (⟨1,by decide⟩, inputIndex 2),
    (⟨1,by decide⟩, inputIndex 1),
    (⟨1,by decide⟩, inputIndex 6),
    (⟨1,by decide⟩, inputIndex 4),
    (⟨1,by decide⟩, inputIndex 13),
    (⟨2,by decide⟩, inputIndex 0),
    (⟨2,by decide⟩, inputIndex 3),
    (⟨2,by decide⟩, inputIndex 9),
    (⟨2,by decide⟩, inputIndex 19),
    (⟨2,by decide⟩, inputIndex 2),
    (⟨2,by decide⟩, inputIndex 1),
    (⟨2,by decide⟩, inputIndex 6),
    (⟨2,by decide⟩, inputIndex 4),
    (⟨3,by decide⟩, inputIndex 0),
    (⟨3,by decide⟩, inputIndex 3),
    (⟨3,by decide⟩, inputIndex 9),
    (⟨3,by decide⟩, inputIndex 19),
    (⟨3,by decide⟩, inputIndex 2),
    (⟨3,by decide⟩, inputIndex 1),
    (⟨3,by decide⟩, inputIndex 6)]

theorem literalRows_injective (m : Model) : Function.Injective (literalRows m) := by
  cases m <;> unfold Function.Injective <;> decide

def normalizedStateQ (m : Model) (t : ℚ) : Fin 6 → ℚ :=
  match m with
  | .Pa => ![2*t,0,t^2,0,t,0]
  | .Me => ![0,t,0,0,t,0]
  | .Le => ![t,t^2/2,t^2/2,t,t,0]
  | .Md => ![0,0,t,t,t^2/2,t]
  | .Ce | .Cd => ![t,t^2/2,t^3/6,t,t^2/2,t]

def modelStatesQ (m : Model) (t : Fin (sampleCount m)) : Fin 6 → ℚ :=
  normalizedStateQ m t.val

noncomputable def modelStates (m : Model) (t : Fin (sampleCount m)) : Fin 6 → ℝ :=
  fun j => (modelStatesQ m t j : ℝ)

noncomputable def minorMatrix (m : Model)
    (h : Fin (sampleCount m) → Fin 6 → ℝ) : Matrix (Fin 34) (Fin 34) ℝ :=
  fun i j => SamplingScaling.entry 4
    (SamplingScaling.sourceShift (h (literalRows m i).1))
    (SamplingScaling.sourceLinear (h (literalRows m i).1))
    (literalRows m i).2 (inputEquiv j)

def expectedQ : Model → ℚ
  | .Pa => 624127031377920
  | .Ce => 1925/1301435304104448
  | .Me => 61917364224
  | .Le => 2125764
  | .Md => 139314069504
  | .Cd => 14105/248832

noncomputable def expected (m : Model) : ℝ := (expectedQ m : ℝ)

theorem expected_pos (m : Model) : 0 < expected m := by
  cases m <;> norm_num [expected, expectedQ]

def exponents : Model → Fin 3 → ℕ
  | .Pa => ![4,31,35]
  | .Ce => ![6,21,51]
  | .Me => ![4,15,66]
  | .Le => ![11,11,46]
  | .Md => ![8,11,50]
  | .Cd => ![11,7,54]

theorem rowExponentSums (m : Model) :
    (fun a : Fin 3 => ∑ i : Fin 34, (((literalRows m i).2).val a).val) = exponents m := by
  cases m <;> decide

end Rows
attribute [local instance] PaperII.DChart.instDecidableEqMonomialIndex_dSampleData
noncomputable def rationalMatrix (m : Model) : Matrix (Fin 34) (Fin 34) ℚ :=
  fun i j => rationalEntry (modelStatesQ m (literalRows m i).1)
    (literalRows m i).2 (inputEquiv j)

theorem minorMatrix_actual_entry (m : Model)
    (h : Fin (sampleCount m) → Fin 6 → ℝ) (i j : Fin 34) :
    minorMatrix m h i j = originalUpperCoefficientPullback
      (Pi.single (inputEquiv j) 1) (h (literalRows m i).1) (literalRows m i).2 :=
  by
    unfold minorMatrix
    exact source_entry_eq_pullback (h (literalRows m i).1) (literalRows m i).2 (inputEquiv j)

theorem rationalMatrix_cast (m : Model) :
    (rationalMatrix m).map (Rat.castHom ℝ) = minorMatrix m (modelStates m) := by
  funext i j
  exact rationalEntry_cast_entry (modelStatesQ m (literalRows m i).1)
    (literalRows m i).2 (inputEquiv j)

def treeMatrix (m : Model) : Matrix (Fin 34) (Fin 34) ℚ :=
  fun i j => treeEntry (modelStatesQ m (literalRows m i).1)
    (literalRows m i).2 (inputIndex j)

theorem treeMatrix_eq (m : Model) : treeMatrix m = rationalMatrix m := by
  funext i j
  simp only [treeMatrix, rationalMatrix, inputEquiv_apply]
  exact treeEntry_eq _ _ _

theorem actual_abs_det_of_rational (m : Model) (q : ℚ)
    (h : |(rationalMatrix m).det| = q) :
    |(minorMatrix m (modelStates m)).det| = (q : ℝ) :=
  abs_det_cast_of_rational (rationalMatrix m) (minorMatrix m (modelStates m))
    (rationalMatrix_cast m) q h

theorem link_integer (m : Model) (A : List Vec) (f : ℤ) (r c : Equiv.Perm (Fin 34))
    (entries : ∀ i j, treeMatrix m (r i) (c j) = atZeroInt (mat A i j))
    (det : (mat A : Matrix (Fin 34) (Fin 34) ℤ).det = f)
    (result : |(f : ℚ) / 1296 ^ 34| = expectedQ m) :
    |(minorMatrix m (modelStates m)).det| = expected m := by
  apply actual_abs_det_of_rational m (expectedQ m)
  rw [← Matrix.abs_det_submatrix_equiv_equiv r c (rationalMatrix m)]
  have h : (rationalMatrix m).submatrix r c = ((1296 : ℚ)⁻¹) •
      (mat A : Matrix (Fin 34) (Fin 34) ℤ).map (fun z : ℤ => (z : ℚ)) := by
    rw [← treeMatrix_eq]
    funext i j
    rw [Matrix.submatrix_apply, entries]
    change atZeroInt (mat A i j) = (1296 : ℚ)⁻¹ * (mat A i j : ℤ)
    rw [atZeroInt, div_eq_mul_inv, mul_comm]
  rw [h, scaled_int_det, det]
  exact result
#print axioms literalRows_injective
#print axioms expected_pos
#print axioms rowExponentSums
#print axioms minorMatrix_actual_entry
#print axioms rationalMatrix_cast
#print axioms treeMatrix_eq
#print axioms actual_abs_det_of_rational
#print axioms link_integer
end PaperII.AChart
