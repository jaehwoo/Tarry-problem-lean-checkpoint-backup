import RUVChartData
import HEComplete
import Mathlib.LinearAlgebra.Matrix.Block

/-! II1451–1477, I1683. The D chart uses nine specific ordered minors.
The two cubic triples and the two cubic quadruples have distinct rows.
Convert only the time index from the recorded natural number to a finite index. -/
open PaperI
namespace PaperII.UVChart

abbrev Model := Cert
abbrev sampleCount := Cert.m

def inputIndex : Fin (Finite78.size78 7) → MonomialIndex 7 := Finite78.inputIndex 7

noncomputable def inputEquiv : Fin (Finite78.size78 7) ≃ MonomialIndex 7 :=
  Finite78.inputEquiv 7 (by decide)

@[simp] theorem inputEquiv_apply (j : Fin (Finite78.size78 7)) : inputEquiv j = inputIndex j := rfl

theorem inputExponentSums :
    (fun a : Fin 3 => ∑ j : Fin (Finite78.size78 7), ((inputIndex j).val a).val) = fun _ => 210 :=
  Finite78.inputExponentSums 7 (by decide)

theorem complete (m : Model) : Finite78.CompleteMinor 7 m.rowId :=
  Finite78.complete_minor _ _ (by decide) (by cases m <;> decide)

theorem count_eq (m : Model) : Finite78.samples m.rowId = m.m := by
  cases m <;> decide

def literalRows (m : Model) (j : Fin (Finite78.size78 7)) : Fin m.m × MonomialIndex 7 :=
  (⟨(Finite78.literalRows 7 m.rowId j).1, (count_eq m) ▸ (complete m).available j⟩,
    (Finite78.literalRows 7 m.rowId j).2)

theorem literalRows_injective (m : Model) : Function.Injective (literalRows m) := by
  intro x y h
  apply (complete m).distinct
  exact congrArg (fun z : Fin m.m × MonomialIndex 7 => (z.1.val,z.2)) h

def exponents (m : Model) : Fin 3 → ℕ := ![m.rx,m.ry,m.rz]

theorem rowExponentSums (m : Model) :
    (fun a : Fin 3 => ∑ i : Fin (Finite78.size78 7), (((literalRows m i).2).val a).val) = exponents m := by
  have h : Finite78.sums 7 m.rowId = exponents m := by cases m <;> rfl
  exact (complete m).output.trans h

def normalizedStateQ (m : Model) := Finite78.modelQ (Finite78.model m.rowId)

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

noncomputable def expected (m : Model) : ℝ :=
  |((Finite78.rationalMinor 7 m.rowId).det : ℝ)|

theorem expected_pos (m : Model) : 0 < expected m := by
  rw [expected,Finite78.det_cast]
  exact abs_pos.mpr (complete m).nonsingular

theorem exact_expected (m : Model) : |(minorMatrix m (modelStates m)).det| = expected m := by
  rw [expected,Finite78.det_cast]
  have he : minorMatrix m (modelStates m) =
      Finite78.sampleMatrix 7 m.rowId (Finite78.modelR m.rowId) := by
    funext i j
    rfl
  exact congrArg (fun A : Matrix (Fin (Finite78.size78 7)) (Fin (Finite78.size78 7)) ℝ => |A.det|) he

#print axioms inputEquiv_apply
#print axioms inputExponentSums
#print axioms complete
#print axioms count_eq
#print axioms literalRows_injective
#print axioms rowExponentSums
#print axioms expected_pos
#print axioms exact_expected


noncomputable local instance (k : ℕ) : DecidableEq (MonomialIndex k) := Classical.decEq _

theorem source_entry_eq_pullback (g : Fin 6 → ℝ) (ν μ : MonomialIndex 7) :
    SamplingScaling.entry 7 (SamplingScaling.sourceShift g)
      (SamplingScaling.sourceLinear g) ν μ =
      originalUpperCoefficientPullback (Pi.single μ 1) g ν := by
  simpa only [originalUpperCoefficientPullback, SamplingScaling.sourceShift,
    SamplingScaling.sourceLinear, originalUpperLinearMatrix] using
    SamplingScaling.entry_eq_coefficientMap (k := 7)
      (SamplingScaling.sourceShift g) (SamplingScaling.sourceLinear g) ν μ


theorem minorMatrix_actual_entry (m : Model)
    (h : Fin (sampleCount m) → Fin 6 → ℝ) (i j : Fin 119) :
    minorMatrix m h i j = originalUpperCoefficientPullback
      (Pi.single (inputEquiv j) 1) (h (literalRows m i).1) (literalRows m i).2 :=
  source_entry_eq_pullback _ _ _


theorem continuous_pullback_entry (μ ν : MonomialIndex 7) :
    Continuous (fun g : Fin 6 → ℝ =>
      originalUpperCoefficientPullback (Pi.single μ 1) g ν) := by
  have h := MvPolynomial.continuous_eval (p :=
    OriginalHaarOrbitPolynomial.orbitPolynomial (Pi.single μ 1) ν)
  simpa only [OriginalHaarOrbitPolynomial.orbitPolynomial_eval] using h

theorem continuous_source_entry (μ ν : MonomialIndex 7) :
    Continuous (fun g : Fin 6 → ℝ => SamplingScaling.entry 7
      (SamplingScaling.sourceShift g) (SamplingScaling.sourceLinear g) ν μ) := by
  simpa only [source_entry_eq_pullback] using continuous_pullback_entry μ ν

theorem continuous_minorMatrix (m : Model) :
    Continuous (fun h : Fin (sampleCount m) → Fin 6 → ℝ => minorMatrix m h) := by
  exact continuous_pi fun i => continuous_pi fun j =>
    (continuous_source_entry (inputEquiv j) (literalRows m i).2).comp
      (continuous_apply (literalRows m i).1)


#print axioms source_entry_eq_pullback
#print axioms minorMatrix_actual_entry
#print axioms continuous_pullback_entry
#print axioms continuous_source_entry
#print axioms continuous_minorMatrix
end PaperII.UVChart
