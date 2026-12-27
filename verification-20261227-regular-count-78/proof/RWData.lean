import RWVSampleData
import RGHeight

/-! II1451, II1475–1481. Index the residual minors by the model and the
specific sample set. The two cubic triples use different output rows.
Cases 10–11 and 17–18 share ordered lists. Cases 12–13 share a row set. -/
open PaperI
namespace PaperII.WRChart
open PaperII.WVChart (inputIndex inputEquiv inputEquiv_apply source_entry_eq_pullback)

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

theorem complete (m : Model) : Finite78.CompleteMinor 8 m.idx :=
  Finite78.complete_minor _ _ (by decide) (model_ok _)

theorem count_eq (m : Model) : Finite78.samples m.idx = sampleCount m := by
  cases m <;> decide

def literalRows (m : Model) (j : Fin (Finite78.size78 8)) : Fin (sampleCount m) × MonomialIndex 8 :=
  (⟨(Finite78.literalRows 8 m.idx j).1, (count_eq m) ▸ (complete m).available j⟩,
    (Finite78.literalRows 8 m.idx j).2)

theorem literalRows_injective (m : Model) : Function.Injective (literalRows m) := by
  intro x y h
  apply (complete m).distinct
  exact congrArg (fun z : Fin (sampleCount m) × MonomialIndex 8 => (z.1.val,z.2)) h

def exponents : Model → Fin 3 → ℕ
  | .Mf => ![141,519,75]
  | .Pf => ![130,330,142]
  | .Cf => ![130,184,256]
  | .Pa => ![130,142,330]
  | .Me => ![141,75,519]
  | .Le => ![130,139,334]
  | .Ce => ![75,236,424]
  | .Md => ![129,130,346]
  | .Cd => ![132,95,430]
  | .Cb => ![112,150,511]

theorem rowExponentSums (m : Model) :
    (fun a : Fin 3 => ∑ i : Fin (Finite78.size78 8), (((literalRows m i).2).val a).val) = exponents m := by
  have h : Finite78.sums 8 m.idx = exponents m := by cases m <;> rfl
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
    (h : Fin (sampleCount m) → Fin 6 → ℝ) : Matrix (Fin (Finite78.size78 8)) (Fin (Finite78.size78 8)) ℝ :=
  fun i j => SamplingScaling.entry 8
    (SamplingScaling.sourceShift (h (literalRows m i).1))
    (SamplingScaling.sourceLinear (h (literalRows m i).1))
    (literalRows m i).2 (inputEquiv j)

theorem minorMatrix_actual_entry (m : Model)
    (h : Fin (sampleCount m) → Fin 6 → ℝ) (i j : Fin (Finite78.size78 8)) :
    minorMatrix m h i j = originalUpperCoefficientPullback
      (Pi.single (inputEquiv j) 1) (h (literalRows m i).1) (literalRows m i).2 :=
  by
    unfold minorMatrix
    exact source_entry_eq_pullback (h (literalRows m i).1) (literalRows m i).2 (inputEquiv j)


noncomputable def expected (m : Model) : ℝ :=
  |((Finite78.rationalMinor 8 m.idx).det : ℝ)|

theorem expected_pos (m : Model) : 0 < expected m := by
  rw [expected,Finite78.det_cast]
  exact abs_pos.mpr (complete m).nonsingular

theorem model_agrees (m : Model) (t : Fin (sampleCount m)) :
    modelStates m t = Finite78.modelR m.idx t.val := by
  cases m <;> rfl

theorem matrix_agrees (m : Model) : minorMatrix m (modelStates m) =
    Finite78.sampleMatrix 8 m.idx (Finite78.modelR m.idx) := by
  funext r j
  simp only [minorMatrix,model_agrees,literalRows,Finite78.sampleMatrix,inputEquiv_apply,inputIndex]

theorem exact_expected (m : Model) : |(minorMatrix m (modelStates m)).det| = expected m := by
  rw [expected,Finite78.det_cast]
  exact congrArg (fun A : Matrix (Fin (Finite78.size78 8)) (Fin (Finite78.size78 8)) ℝ => |A.det|) (matrix_agrees m)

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
end PaperII.WRChart
