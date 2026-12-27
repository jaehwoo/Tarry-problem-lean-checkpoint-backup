import HNVSampleData
import HNHeight

/-! II1578–1590. Index the residual minors by the model and the
specific sample set. The two cubic triples use different output rows.
Cases 10–11 and 17–18 share ordered lists. Cases 12–13 share a row set. -/
open PaperI
namespace PaperII.NRChart
open PaperII.NVChart (inputIndex inputEquiv inputEquiv_apply source_entry_eq_pullback)

inductive Model | Mf | Pf | Cf | Pa | Me | Le | Ce | Md | Cd | Cb
  deriving DecidableEq, Fintype

def sampleCount : Model → ℕ
  | .Ce | .Cb => 3
  | _ => 4

def Model.idx : Model → ℕ
  | .Mf => 10
  | .Pf => 12
  | .Cf => 14
  | .Pa => 15
  | .Me => 17
  | .Le => 19
  | .Ce => 16
  | .Md => 21
  | .Cd => 22
  | .Cb => 20

noncomputable local instance (r : ℕ) : DecidableEq (MonomialIndex r) := Classical.decEq _

theorem model_ok (c : Model) : 1 ≤ c.idx ∧ c.idx ≤ 22 := by cases c <;> decide

theorem complete (m : Model) : Finite9.CompleteMinor m.idx :=
  Finite9.complete_minor _ (model_ok _)

theorem count_eq (m : Model) : Finite78.samples m.idx = sampleCount m := by
  cases m <;> decide

def literalRows (m : Model) (j : Finite9.Full) : Fin (sampleCount m) × MonomialIndex 9 :=
  (⟨(Finite9.fullRows m.idx j).1, (count_eq m) ▸ (complete m).available j⟩,
    (Finite9.fullRows m.idx j).2)

theorem literalRows_injective (m : Model) : Function.Injective (literalRows m) := by
  intro x y h
  apply (complete m).distinct
  exact congrArg (fun z : Fin (sampleCount m) × MonomialIndex 9 => (z.1.val,z.2)) h

def exponents : Model → Fin 3 → ℕ
  | .Mf => ![165,825,240]
  | .Pf => ![154,495,448]
  | .Cf => ![154,346,565]
  | .Pa => ![154,448,495]
  | .Me => ![165,240,825]
  | .Le => ![154,301,643]
  | .Ce => ![114,399,717]
  | .Md => ![294,154,652]
  | .Cd => ![202,165,785]
  | .Cb => ![182,251,835]

theorem rowExponentSums (m : Model) :
    (fun a : Fin 3 => ∑ i : Finite9.Full, (((literalRows m i).2).val a).val) = exponents m := by
  have h : Finite9.sums m.idx = exponents m := by cases m <;> rfl
  exact (complete m).output.trans h

def normalizedStateQ (m : Model) (t : ℚ) : Fin 6 → ℚ :=
  match m with
  | .Mf => ![t,0,0,0,0,t]
  | .Pf => ![0,t,t^2/2,0,0,t]
  | .Pa => ![2*t,0,t^2,0,t,0]
  | .Me => ![0,t,0,0,t,0]
  | .Le => ![t,t^2/2,t^2/2,t,t,0]
  | .Md => ![0,0,t,t,t^2/2,t]
  | .Cf | .Ce | .Cd | .Cb => ![t,t^2/2,t^3/6,t,t^2/2,t]

def modelStatesQ (m : Model) (t : Fin (sampleCount m)) : Fin 6 → ℚ :=
  normalizedStateQ m t.val

noncomputable def modelStates (m : Model) (t : Fin (sampleCount m)) : Fin 6 → ℝ :=
  fun j => (modelStatesQ m t j : ℝ)

noncomputable def minorMatrix (m : Model)
    (h : Fin (sampleCount m) → Fin 6 → ℝ) : Matrix (Finite9.Full) (Finite9.Full) ℝ :=
  fun i j => SamplingScaling.entry 9
    (SamplingScaling.sourceShift (h (literalRows m i).1))
    (SamplingScaling.sourceLinear (h (literalRows m i).1))
    (literalRows m i).2 (inputEquiv j)

theorem minorMatrix_actual_entry (m : Model)
    (h : Fin (sampleCount m) → Fin 6 → ℝ) (i j : Finite9.Full) :
    minorMatrix m h i j = originalUpperCoefficientPullback
      (Pi.single (inputEquiv j) 1) (h (literalRows m i).1) (literalRows m i).2 :=
  by
    unfold minorMatrix
    exact source_entry_eq_pullback (h (literalRows m i).1) (literalRows m i).2 (inputEquiv j)


noncomputable def expected (m : Model) : ℝ :=
  |((Finite9.rationalMinor m.idx).det : ℝ)|

theorem expected_pos (m : Model) : 0 < expected m := by
  rw [expected,Finite9.det_cast]
  exact abs_pos.mpr (complete m).nonsingular

theorem model_agrees (m : Model) (t : Fin (sampleCount m)) :
    modelStates m t = Finite78.modelR m.idx t.val := by
  cases m <;> rfl

theorem matrix_agrees (m : Model) : minorMatrix m (modelStates m) =
    Finite9.sampleMatrix m.idx (Finite78.modelR m.idx) := by
  funext r j
  simp only [minorMatrix,model_agrees,literalRows,Finite9.sampleMatrix,inputEquiv_apply,inputIndex]

theorem exact_expected (m : Model) : |(minorMatrix m (modelStates m)).det| = expected m := by
  rw [expected,Finite9.det_cast]
  exact congrArg (fun A : Matrix (Finite9.Full) (Finite9.Full) ℝ => |A.det|) (matrix_agrees m)

#print axioms model_ok
#print axioms complete
#print axioms count_eq
#print axioms literalRows_injective
#print axioms rowExponentSums
#print axioms minorMatrix_actual_entry
#print axioms expected_pos
#print axioms model_agrees
#print axioms matrix_agrees
#print axioms exact_expected
end PaperII.NRChart
