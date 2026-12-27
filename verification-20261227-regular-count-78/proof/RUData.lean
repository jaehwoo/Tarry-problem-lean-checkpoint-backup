import RUVSampleData
import RGHeight

/-! II1451, II1475–1481. Index the residual minors by the model and the
specific sample set. The two cubic triples use different output rows.
Cases 10–11 and 17–18 share ordered lists. Cases 12–13 share a row set. -/
open PaperI
namespace PaperII.URChart
open PaperII.UVChart (inputIndex inputEquiv inputEquiv_apply source_entry_eq_pullback)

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

theorem complete (m : Model) : Finite78.CompleteMinor 7 m.idx :=
  Finite78.complete_minor _ _ (by decide) (model_ok _)

theorem count_eq (m : Model) : Finite78.samples m.idx = sampleCount m := by
  cases m <;> decide

def literalRows (m : Model) (j : Fin (Finite78.size78 7)) : Fin (sampleCount m) × MonomialIndex 7 :=
  (⟨(Finite78.literalRows 7 m.idx j).1, (count_eq m) ▸ (complete m).available j⟩,
    (Finite78.literalRows 7 m.idx j).2)

theorem literalRows_injective (m : Model) : Function.Injective (literalRows m) := by
  intro x y h
  apply (complete m).distinct
  exact congrArg (fun z : Fin (sampleCount m) × MonomialIndex 7 => (z.1.val,z.2)) h

def exponents : Model → Fin 3 → ℕ
  | .Mf => ![86,334,44]
  | .Pf => ![80,210,91]
  | .Cf => ![78,117,166]
  | .Pa => ![80,91,210]
  | .Me => ![86,44,334]
  | .Le => ![80,88,213]
  | .Ce => ![45,148,273]
  | .Md => ![82,80,220]
  | .Cd => ![81,59,274]
  | .Cb => ![69,93,328]

theorem rowExponentSums (m : Model) :
    (fun a : Fin 3 => ∑ i : Fin (Finite78.size78 7), (((literalRows m i).2).val a).val) = exponents m := by
  have h : Finite78.sums 7 m.idx = exponents m := by cases m <;> rfl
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
    (h : Fin (sampleCount m) → Fin 6 → ℝ) : Matrix (Fin (Finite78.size78 7)) (Fin (Finite78.size78 7)) ℝ :=
  fun i j => SamplingScaling.entry 7
    (SamplingScaling.sourceShift (h (literalRows m i).1))
    (SamplingScaling.sourceLinear (h (literalRows m i).1))
    (literalRows m i).2 (inputEquiv j)

theorem minorMatrix_actual_entry (m : Model)
    (h : Fin (sampleCount m) → Fin 6 → ℝ) (i j : Fin (Finite78.size78 7)) :
    minorMatrix m h i j = originalUpperCoefficientPullback
      (Pi.single (inputEquiv j) 1) (h (literalRows m i).1) (literalRows m i).2 :=
  by
    unfold minorMatrix
    exact source_entry_eq_pullback (h (literalRows m i).1) (literalRows m i).2 (inputEquiv j)


noncomputable def expected (m : Model) : ℝ :=
  |((Finite78.rationalMinor 7 m.idx).det : ℝ)|

theorem expected_pos (m : Model) : 0 < expected m := by
  rw [expected,Finite78.det_cast]
  exact abs_pos.mpr (complete m).nonsingular

theorem model_agrees (m : Model) (t : Fin (sampleCount m)) :
    modelStates m t = Finite78.modelR m.idx t.val := by
  cases m <;> rfl

theorem matrix_agrees (m : Model) : minorMatrix m (modelStates m) =
    Finite78.sampleMatrix 7 m.idx (Finite78.modelR m.idx) := by
  funext r j
  simp only [minorMatrix,model_agrees,literalRows,Finite78.sampleMatrix,inputEquiv_apply,inputIndex]

theorem exact_expected (m : Model) : |(minorMatrix m (modelStates m)).det| = expected m := by
  rw [expected,Finite78.det_cast]
  exact congrArg (fun A : Matrix (Fin (Finite78.size78 7)) (Fin (Finite78.size78 7)) ℝ => |A.det|) (matrix_agrees m)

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
end PaperII.URChart
