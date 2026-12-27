import HNVChartData
import HEModel
import HNRows
import Mathlib.LinearAlgebra.Matrix.Block

/-! II1578–1590, I1683. The D chart uses nine specific ordered minors.
The two cubic triples and the two cubic quadruples have distinct rows.
Convert only the time index from the recorded natural number to a finite index. -/
open PaperI
namespace PaperII.NVChart

abbrev Model := Cert
abbrev sampleCount := Cert.m

def inputIndex : Finite9.Full → MonomialIndex 9 := Finite9.fullInput

noncomputable def inputEquiv : Finite9.Full ≃ MonomialIndex 9 :=
  Finite9.inputEquiv

@[simp] theorem inputEquiv_apply (j : Finite9.Full) : inputEquiv j = inputIndex j := rfl

theorem inputExponentSums :
    (fun a : Fin 3 => ∑ j : Finite9.Full, ((inputIndex j).val a).val) = fun _ => 495 :=
  by simpa only [Finite9.chi_nine] using Finite9.inputExponentSums

theorem rowId_bounds (m : Model) : 1 ≤ m.rowId ∧ m.rowId ≤ 22 := by
  cases m <;> decide

theorem count_eq (m : Model) : Finite78.samples m.rowId = m.m := by
  cases m <;> decide

def literalRows (m : Model) (j : Finite9.Full) : Fin m.m × MonomialIndex 9 :=
  (⟨(Finite9.fullRows m.rowId j).1, (count_eq m) ▸ Finite9.full_sample_lt _ (rowId_bounds m) j⟩,
    (Finite9.fullRows m.rowId j).2)

theorem literalRows_injective (m : Model) : Function.Injective (literalRows m) := by
  intro x y h
  apply Finite9.fullRows_injective _ (rowId_bounds m)
  exact congrArg (fun z : Fin m.m × MonomialIndex 9 => (z.1.val,z.2)) h

def exponents (m : Model) : Fin 3 → ℕ := ![m.rx,m.ry,m.rz]

theorem rowExponentSums (m : Model) :
    (fun a : Fin 3 => ∑ i : Finite9.Full, (((literalRows m i).2).val a).val) = exponents m := by
  have h : Finite9.sums m.rowId = exponents m := by cases m <;> rfl
  exact (Finite9.rowExponentSums _ (rowId_bounds m)).trans h

def normalizedStateQ (m : Model) := Finite78.modelQ (Finite78.model m.rowId)

def modelStatesQ (m : Model) (t : Fin (sampleCount m)) : Fin 6 → ℚ :=
  normalizedStateQ m t.val

noncomputable def modelStates (m : Model) (t : Fin (sampleCount m)) : Fin 6 → ℝ :=
  fun j => (modelStatesQ m t j : ℝ)

noncomputable def minorMatrix (m : Model)
    (h : Fin (sampleCount m) → Fin 6 → ℝ) : Matrix Finite9.Full Finite9.Full ℝ :=
  fun i j => SamplingScaling.entry 9
    (SamplingScaling.sourceShift (h (literalRows m i).1))
    (SamplingScaling.sourceLinear (h (literalRows m i).1))
    (literalRows m i).2 (inputEquiv j)

noncomputable def expected (m : Model) : ℝ :=
  |(minorMatrix m (modelStates m)).det|

#print axioms inputEquiv_apply
#print axioms inputExponentSums
#print axioms rowId_bounds
#print axioms count_eq
#print axioms literalRows_injective
#print axioms rowExponentSums


noncomputable local instance (k : ℕ) : DecidableEq (MonomialIndex k) := Classical.decEq _

theorem source_entry_eq_pullback (g : Fin 6 → ℝ) (ν μ : MonomialIndex 9) :
    SamplingScaling.entry 9 (SamplingScaling.sourceShift g)
      (SamplingScaling.sourceLinear g) ν μ =
      originalUpperCoefficientPullback (Pi.single μ 1) g ν := by
  simpa only [originalUpperCoefficientPullback, SamplingScaling.sourceShift,
    SamplingScaling.sourceLinear, originalUpperLinearMatrix] using
    SamplingScaling.entry_eq_coefficientMap (k := 9)
      (SamplingScaling.sourceShift g) (SamplingScaling.sourceLinear g) ν μ


theorem minorMatrix_actual_entry (m : Model)
    (h : Fin (sampleCount m) → Fin 6 → ℝ) (i j : Finite9.Full) :
    minorMatrix m h i j = originalUpperCoefficientPullback
      (Pi.single (inputEquiv j) 1) (h (literalRows m i).1) (literalRows m i).2 :=
  source_entry_eq_pullback _ _ _


theorem continuous_pullback_entry (μ ν : MonomialIndex 9) :
    Continuous (fun g : Fin 6 → ℝ =>
      originalUpperCoefficientPullback (Pi.single μ 1) g ν) := by
  have h := MvPolynomial.continuous_eval (p :=
    OriginalHaarOrbitPolynomial.orbitPolynomial (Pi.single μ 1) ν)
  simpa only [OriginalHaarOrbitPolynomial.orbitPolynomial_eval] using h

theorem continuous_source_entry (μ ν : MonomialIndex 9) :
    Continuous (fun g : Fin 6 → ℝ => SamplingScaling.entry 9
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
end PaperII.NVChart
