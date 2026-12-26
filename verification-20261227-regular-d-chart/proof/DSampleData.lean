import DChartData
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.Algebra.MvPolynomial
import PaperILean.OriginalHaarOrbitPolynomial
import PaperILean.SamplingScalingStage

/-! Exact regular d-chart samples from I1672–1685 and S738–818.
The coefficient expansion and rational cast proofs follow the residual
certificate library. Row selection, affine tuples and target values are
the regular chart's own data. -/
open scoped BigOperators
namespace PaperII.DChart
open PaperI

abbrev Model := Cert
abbrev sampleCount := Cert.m

local instance : DecidableEq (MonomialIndex 4) := by
  unfold MonomialIndex
  infer_instance

def inputIndex : Fin 34 → MonomialIndex 4 :=
  ![⟨![0,0,1], by decide⟩,
    ⟨![0,1,0], by decide⟩,
    ⟨![1,0,0], by decide⟩,
    ⟨![0,0,2], by decide⟩,
    ⟨![0,1,1], by decide⟩,
    ⟨![0,2,0], by decide⟩,
    ⟨![1,0,1], by decide⟩,
    ⟨![1,1,0], by decide⟩,
    ⟨![2,0,0], by decide⟩,
    ⟨![0,0,3], by decide⟩,
    ⟨![0,1,2], by decide⟩,
    ⟨![0,2,1], by decide⟩,
    ⟨![0,3,0], by decide⟩,
    ⟨![1,0,2], by decide⟩,
    ⟨![1,1,1], by decide⟩,
    ⟨![1,2,0], by decide⟩,
    ⟨![2,0,1], by decide⟩,
    ⟨![2,1,0], by decide⟩,
    ⟨![3,0,0], by decide⟩,
    ⟨![0,0,4], by decide⟩,
    ⟨![0,1,3], by decide⟩,
    ⟨![0,2,2], by decide⟩,
    ⟨![0,3,1], by decide⟩,
    ⟨![0,4,0], by decide⟩,
    ⟨![1,0,3], by decide⟩,
    ⟨![1,1,2], by decide⟩,
    ⟨![1,2,1], by decide⟩,
    ⟨![1,3,0], by decide⟩,
    ⟨![2,0,2], by decide⟩,
    ⟨![2,1,1], by decide⟩,
    ⟨![2,2,0], by decide⟩,
    ⟨![3,0,1], by decide⟩,
    ⟨![3,1,0], by decide⟩,
    ⟨![4,0,0], by decide⟩]

theorem inputIndex_bijective : Function.Bijective inputIndex := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide

noncomputable def inputEquiv : Fin 34 ≃ MonomialIndex 4 :=
  Equiv.ofBijective inputIndex inputIndex_bijective

@[simp] theorem inputEquiv_apply (j : Fin 34) : inputEquiv j = inputIndex j := rfl

def literalRows : (m : Model) → Fin 34 → Fin (sampleCount m) × MonomialIndex 4
  | .L4 => ![(⟨0,by decide⟩, inputIndex 0),
    (⟨0,by decide⟩, inputIndex 3),
    (⟨0,by decide⟩, inputIndex 9),
    (⟨0,by decide⟩, inputIndex 19),
    (⟨0,by decide⟩, inputIndex 4),
    (⟨0,by decide⟩, inputIndex 10),
    (⟨0,by decide⟩, inputIndex 20),
    (⟨0,by decide⟩, inputIndex 5),
    (⟨0,by decide⟩, inputIndex 11),
    (⟨0,by decide⟩, inputIndex 21),
    (⟨0,by decide⟩, inputIndex 24),
    (⟨0,by decide⟩, inputIndex 22),
    (⟨0,by decide⟩, inputIndex 23),
    (⟨1,by decide⟩, inputIndex 0),
    (⟨1,by decide⟩, inputIndex 3),
    (⟨1,by decide⟩, inputIndex 9),
    (⟨1,by decide⟩, inputIndex 19),
    (⟨1,by decide⟩, inputIndex 10),
    (⟨1,by decide⟩, inputIndex 20),
    (⟨1,by decide⟩, inputIndex 11),
    (⟨1,by decide⟩, inputIndex 21),
    (⟨2,by decide⟩, inputIndex 0),
    (⟨2,by decide⟩, inputIndex 3),
    (⟨2,by decide⟩, inputIndex 9),
    (⟨2,by decide⟩, inputIndex 19),
    (⟨2,by decide⟩, inputIndex 10),
    (⟨2,by decide⟩, inputIndex 20),
    (⟨2,by decide⟩, inputIndex 11),
    (⟨2,by decide⟩, inputIndex 21),
    (⟨3,by decide⟩, inputIndex 3),
    (⟨3,by decide⟩, inputIndex 9),
    (⟨3,by decide⟩, inputIndex 19),
    (⟨3,by decide⟩, inputIndex 20),
    (⟨3,by decide⟩, inputIndex 21)]
  | .Q3 => ![(⟨0,by decide⟩, inputIndex 0),
    (⟨0,by decide⟩, inputIndex 3),
    (⟨0,by decide⟩, inputIndex 9),
    (⟨0,by decide⟩, inputIndex 19),
    (⟨0,by decide⟩, inputIndex 1),
    (⟨0,by decide⟩, inputIndex 4),
    (⟨0,by decide⟩, inputIndex 10),
    (⟨0,by decide⟩, inputIndex 20),
    (⟨0,by decide⟩, inputIndex 2),
    (⟨0,by decide⟩, inputIndex 5),
    (⟨0,by decide⟩, inputIndex 6),
    (⟨0,by decide⟩, inputIndex 21),
    (⟨1,by decide⟩, inputIndex 0),
    (⟨1,by decide⟩, inputIndex 3),
    (⟨1,by decide⟩, inputIndex 9),
    (⟨1,by decide⟩, inputIndex 19),
    (⟨1,by decide⟩, inputIndex 1),
    (⟨1,by decide⟩, inputIndex 4),
    (⟨1,by decide⟩, inputIndex 10),
    (⟨1,by decide⟩, inputIndex 20),
    (⟨1,by decide⟩, inputIndex 2),
    (⟨1,by decide⟩, inputIndex 5),
    (⟨1,by decide⟩, inputIndex 6),
    (⟨2,by decide⟩, inputIndex 0),
    (⟨2,by decide⟩, inputIndex 3),
    (⟨2,by decide⟩, inputIndex 9),
    (⟨2,by decide⟩, inputIndex 19),
    (⟨2,by decide⟩, inputIndex 1),
    (⟨2,by decide⟩, inputIndex 4),
    (⟨2,by decide⟩, inputIndex 10),
    (⟨2,by decide⟩, inputIndex 20),
    (⟨2,by decide⟩, inputIndex 2),
    (⟨2,by decide⟩, inputIndex 5),
    (⟨2,by decide⟩, inputIndex 6)]
  | .P4 => ![(⟨0,by decide⟩, inputIndex 0),
    (⟨0,by decide⟩, inputIndex 3),
    (⟨0,by decide⟩, inputIndex 1),
    (⟨0,by decide⟩, inputIndex 2),
    (⟨0,by decide⟩, inputIndex 9),
    (⟨0,by decide⟩, inputIndex 6),
    (⟨0,by decide⟩, inputIndex 19),
    (⟨0,by decide⟩, inputIndex 13),
    (⟨0,by decide⟩, inputIndex 8),
    (⟨0,by decide⟩, inputIndex 16),
    (⟨0,by decide⟩, inputIndex 28),
    (⟨0,by decide⟩, inputIndex 18),
    (⟨0,by decide⟩, inputIndex 33),
    (⟨1,by decide⟩, inputIndex 0),
    (⟨1,by decide⟩, inputIndex 3),
    (⟨1,by decide⟩, inputIndex 1),
    (⟨1,by decide⟩, inputIndex 2),
    (⟨1,by decide⟩, inputIndex 6),
    (⟨1,by decide⟩, inputIndex 13),
    (⟨1,by decide⟩, inputIndex 8),
    (⟨1,by decide⟩, inputIndex 18),
    (⟨2,by decide⟩, inputIndex 0),
    (⟨2,by decide⟩, inputIndex 3),
    (⟨2,by decide⟩, inputIndex 1),
    (⟨2,by decide⟩, inputIndex 2),
    (⟨2,by decide⟩, inputIndex 6),
    (⟨2,by decide⟩, inputIndex 13),
    (⟨2,by decide⟩, inputIndex 8),
    (⟨2,by decide⟩, inputIndex 18),
    (⟨3,by decide⟩, inputIndex 0),
    (⟨3,by decide⟩, inputIndex 3),
    (⟨3,by decide⟩, inputIndex 1),
    (⟨3,by decide⟩, inputIndex 2),
    (⟨3,by decide⟩, inputIndex 8)]
  | .M5 => ![(⟨0,by decide⟩, inputIndex 0),
    (⟨0,by decide⟩, inputIndex 3),
    (⟨0,by decide⟩, inputIndex 9),
    (⟨0,by decide⟩, inputIndex 19),
    (⟨0,by decide⟩, inputIndex 1),
    (⟨0,by decide⟩, inputIndex 4),
    (⟨0,by decide⟩, inputIndex 10),
    (⟨0,by decide⟩, inputIndex 2),
    (⟨0,by decide⟩, inputIndex 5),
    (⟨1,by decide⟩, inputIndex 0),
    (⟨1,by decide⟩, inputIndex 3),
    (⟨1,by decide⟩, inputIndex 9),
    (⟨1,by decide⟩, inputIndex 19),
    (⟨1,by decide⟩, inputIndex 1),
    (⟨1,by decide⟩, inputIndex 4),
    (⟨1,by decide⟩, inputIndex 10),
    (⟨1,by decide⟩, inputIndex 2),
    (⟨2,by decide⟩, inputIndex 0),
    (⟨2,by decide⟩, inputIndex 3),
    (⟨2,by decide⟩, inputIndex 9),
    (⟨2,by decide⟩, inputIndex 19),
    (⟨2,by decide⟩, inputIndex 1),
    (⟨2,by decide⟩, inputIndex 4),
    (⟨2,by decide⟩, inputIndex 10),
    (⟨2,by decide⟩, inputIndex 2),
    (⟨3,by decide⟩, inputIndex 0),
    (⟨3,by decide⟩, inputIndex 3),
    (⟨3,by decide⟩, inputIndex 9),
    (⟨3,by decide⟩, inputIndex 19),
    (⟨3,by decide⟩, inputIndex 2),
    (⟨4,by decide⟩, inputIndex 0),
    (⟨4,by decide⟩, inputIndex 3),
    (⟨4,by decide⟩, inputIndex 9),
    (⟨4,by decide⟩, inputIndex 19)]
  | .L5 => ![(⟨0,by decide⟩, inputIndex 0),
    (⟨0,by decide⟩, inputIndex 3),
    (⟨0,by decide⟩, inputIndex 9),
    (⟨0,by decide⟩, inputIndex 19),
    (⟨0,by decide⟩, inputIndex 10),
    (⟨0,by decide⟩, inputIndex 20),
    (⟨0,by decide⟩, inputIndex 6),
    (⟨0,by decide⟩, inputIndex 13),
    (⟨0,by decide⟩, inputIndex 24),
    (⟨0,by decide⟩, inputIndex 28),
    (⟨1,by decide⟩, inputIndex 0),
    (⟨1,by decide⟩, inputIndex 3),
    (⟨1,by decide⟩, inputIndex 9),
    (⟨1,by decide⟩, inputIndex 19),
    (⟨1,by decide⟩, inputIndex 10),
    (⟨1,by decide⟩, inputIndex 20),
    (⟨1,by decide⟩, inputIndex 13),
    (⟨1,by decide⟩, inputIndex 24),
    (⟨2,by decide⟩, inputIndex 0),
    (⟨2,by decide⟩, inputIndex 3),
    (⟨2,by decide⟩, inputIndex 9),
    (⟨2,by decide⟩, inputIndex 19),
    (⟨2,by decide⟩, inputIndex 20),
    (⟨2,by decide⟩, inputIndex 13),
    (⟨2,by decide⟩, inputIndex 24),
    (⟨3,by decide⟩, inputIndex 3),
    (⟨3,by decide⟩, inputIndex 9),
    (⟨3,by decide⟩, inputIndex 19),
    (⟨3,by decide⟩, inputIndex 20),
    (⟨3,by decide⟩, inputIndex 24),
    (⟨4,by decide⟩, inputIndex 3),
    (⟨4,by decide⟩, inputIndex 9),
    (⟨4,by decide⟩, inputIndex 19),
    (⟨4,by decide⟩, inputIndex 24)]
  | .R4 => ![(⟨0,by decide⟩, inputIndex 0),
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
  | .Q4 => ![(⟨0,by decide⟩, inputIndex 0),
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
  | .L4 | .L5 => ![t,t^2/2,0,t,0,0]
  | .Q3 | .Q4 => ![t,t^2/2,t^3/6,t,t^2/2,t]
  | .P4 => ![0,0,0,t,t^2/2,t]
  | .M5 => ![0,0,t,t,0,0]
  | .R4 => ![0,0,t,t,t^2/2,t]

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
  | .L4 => 531441/1024
  | .Q3 => 1925/867623536069632
  | .P4 => 18600435/64
  | .M5 => 15850845241344
  | .L5 => 9795520512
  | .R4 => 139314069504
  | .Q4 => 14105/248832

noncomputable def expected (m : Model) : ℝ := (expectedQ m : ℝ)

theorem expected_pos (m : Model) : 0 < expected m := by
  cases m <;> norm_num [expected, expectedQ]

def exponents (m : Model) : Fin 3 → ℕ := ![m.rx,m.ry,m.rz]

theorem rowExponentSums (m : Model) :
    (fun a : Fin 3 => ∑ i : Fin 34, (((literalRows m i).2).val a).val) = exponents m := by
  cases m <;> decide

theorem inputExponentSums :
    (fun a : Fin 3 => ∑ j : Fin 34, ((inputIndex j).val a).val) = fun _ => 35 := by decide

theorem exponent_loss_bound (m : Model) :
    ∑ a : Fin 3, |(35 : ℤ) - (exponents m a : ℤ)| ≤ 106 := by
  cases m <;> decide

end PaperII.DChart

/- From PortfolioSlopesCoefficients.lean -/

/-! Exact rational and real versions of the source coefficient formula. -/
open scoped BigOperators
namespace PaperII.DChart
open PaperI

noncomputable local instance (k : ℕ) : DecidableEq (MonomialIndex k) := Classical.decEq _

attribute [local irreducible] inputIndex inputEquiv literalRows modelStatesQ

/-- Literal multinomial coefficient of the three substituted coordinates. -/
noncomputable def rationalEntry (g : Fin 6 → ℚ) (ν μ : MonomialIndex 4) : ℚ :=
  MvPolynomial.coeff (monomialExponent ν)
    (((MvPolynomial.X 0 + MvPolynomial.C (g 0) * MvPolynomial.X 1 +
        MvPolynomial.C (g 1) * MvPolynomial.X 2 + MvPolynomial.C (g 2)) ^
      (μ.val 0).val) *
    ((MvPolynomial.X 1 + MvPolynomial.C (g 3) * MvPolynomial.X 2 +
        MvPolynomial.C (g 4)) ^ (μ.val 1).val) *
    ((MvPolynomial.X 2 + MvPolynomial.C (g 5)) ^ (μ.val 2).val))

noncomputable def rationalMatrix (m : Model) : Matrix (Fin 34) (Fin 34) ℚ :=
  fun i j => rationalEntry (modelStatesQ m (literalRows m i).1)
    (literalRows m i).2 (inputEquiv j)

theorem source_entry_eq_pullback (g : Fin 6 → ℝ) (ν μ : MonomialIndex 4) :
    SamplingScaling.entry 4 (SamplingScaling.sourceShift g)
      (SamplingScaling.sourceLinear g) ν μ =
      originalUpperCoefficientPullback (Pi.single μ 1) g ν := by
  simpa only [originalUpperCoefficientPullback, SamplingScaling.sourceShift,
    SamplingScaling.sourceLinear, originalUpperLinearMatrix] using
    SamplingScaling.entry_eq_coefficientMap (k := 4)
      (SamplingScaling.sourceShift g) (SamplingScaling.sourceLinear g) ν μ

theorem rationalEntry_cast (g : Fin 6 → ℚ) (ν μ : MonomialIndex 4) :
    (rationalEntry g ν μ : ℝ) =
      originalUpperCoefficientPullback (Pi.single μ 1) (fun j => (g j : ℝ)) ν := by
  rw [← source_entry_eq_pullback, SamplingScaling.source_entry_literal]
  unfold rationalEntry
  have he := MvPolynomial.coeff_map (Rat.castHom ℝ)
    (((MvPolynomial.X 0 + MvPolynomial.C (g 0) * MvPolynomial.X 1 +
        MvPolynomial.C (g 1) * MvPolynomial.X 2 + MvPolynomial.C (g 2)) ^
      (μ.val 0).val) *
    ((MvPolynomial.X 1 + MvPolynomial.C (g 3) * MvPolynomial.X 2 +
        MvPolynomial.C (g 4)) ^ (μ.val 1).val) *
    ((MvPolynomial.X 2 + MvPolynomial.C (g 5)) ^ (μ.val 2).val)) (monomialExponent ν)
  simpa only [map_mul, map_pow, map_add, MvPolynomial.map_X, MvPolynomial.map_C,
    Rat.coe_castHom] using he.symm

theorem minorMatrix_actual_entry (m : Model)
    (h : Fin (sampleCount m) → Fin 6 → ℝ) (i j : Fin 34) :
    minorMatrix m h i j = originalUpperCoefficientPullback
      (Pi.single (inputEquiv j) 1) (h (literalRows m i).1) (literalRows m i).2 :=
  source_entry_eq_pullback _ _ _

theorem rationalEntry_cast_entry (g : Fin 6 → ℚ) (ν μ : MonomialIndex 4) :
    (rationalEntry g ν μ : ℝ) =
      SamplingScaling.entry 4 (SamplingScaling.sourceShift (fun j => (g j : ℝ)))
        (SamplingScaling.sourceLinear (fun j => (g j : ℝ))) ν μ :=
  (rationalEntry_cast g ν μ).trans (source_entry_eq_pullback _ ν μ).symm

theorem rationalMatrix_cast (m : Model) :
    (rationalMatrix m).map (Rat.castHom ℝ) = minorMatrix m (modelStates m) := by
  funext i j
  exact rationalEntry_cast_entry (modelStatesQ m (literalRows m i).1)
    (literalRows m i).2 (inputEquiv j)

theorem continuous_pullback_entry (μ ν : MonomialIndex 4) :
    Continuous (fun g : Fin 6 → ℝ =>
      originalUpperCoefficientPullback (Pi.single μ 1) g ν) := by
  have h := MvPolynomial.continuous_eval (p :=
    OriginalHaarOrbitPolynomial.orbitPolynomial (Pi.single μ 1) ν)
  simpa only [OriginalHaarOrbitPolynomial.orbitPolynomial_eval] using h

theorem continuous_source_entry (μ ν : MonomialIndex 4) :
    Continuous (fun g : Fin 6 → ℝ => SamplingScaling.entry 4
      (SamplingScaling.sourceShift g) (SamplingScaling.sourceLinear g) ν μ) := by
  simpa only [source_entry_eq_pullback] using continuous_pullback_entry μ ν

theorem continuous_minorMatrix (m : Model) :
    Continuous (fun h : Fin (sampleCount m) → Fin 6 → ℝ => minorMatrix m h) := by
  exact continuous_pi fun i => continuous_pi fun j =>
    (continuous_source_entry (inputEquiv j) (literalRows m i).2).comp
      (continuous_apply (literalRows m i).1)


abbrev ExponentTriple := ℕ × ℕ × ℕ
abbrev RationalTerm := ExponentTriple × ℚ

def addTriple (e f : ExponentTriple) : ExponentTriple :=
  (e.1 + f.1, e.2.1 + f.2.1, e.2.2 + f.2.2)

noncomputable def tripleExponent (e : ExponentTriple) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 e.1 + Finsupp.single 1 e.2.1 + Finsupp.single 2 e.2.2

theorem tripleExponent_add (e f : ExponentTriple) :
    tripleExponent (addTriple e f) = tripleExponent e + tripleExponent f := by
  ext i
  fin_cases i <;> simp [tripleExponent, addTriple]

theorem tripleExponent_injective : Function.Injective tripleExponent := by
  intro e f h
  have h0 := congrArg (fun v : Fin 3 →₀ ℕ => v 0) h
  have h1 := congrArg (fun v : Fin 3 →₀ ℕ => v 1) h
  have h2 := congrArg (fun v : Fin 3 →₀ ℕ => v 2) h
  simp [tripleExponent] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

noncomputable def termsEval : List RationalTerm → MvPolynomial (Fin 3) ℚ
  | [] => 0
  | (e,a) :: p => MvPolynomial.monomial (tripleExponent e) a + termsEval p

def termsMul : List RationalTerm → List RationalTerm → List RationalTerm
  | [], _ => []
  | (e,a) :: p, q => q.map (fun v => (addTriple e v.1, a*v.2)) ++ termsMul p q

def termsPow (p : List RationalTerm) : ℕ → List RationalTerm
  | 0 => [((0,0,0),1)]
  | n+1 => termsMul (termsPow p n) p

def termsCoeff (e : ExponentTriple) : List RationalTerm → ℚ
  | [] => 0
  | (f,a) :: p => (if e = f then a else 0) + termsCoeff e p

theorem termsEval_append (p q : List RationalTerm) :
    termsEval (p ++ q) = termsEval p + termsEval q := by
  induction p with
  | nil => simp [termsEval]
  | cons t p ih =>
    rcases t with ⟨e,a⟩
    simp [termsEval, ih, add_assoc]

theorem termsEval_scaled (e : ExponentTriple) (a : ℚ) (q : List RationalTerm) :
    termsEval (q.map (fun v => (addTriple e v.1, a*v.2))) =
      MvPolynomial.monomial (tripleExponent e) a * termsEval q := by
  induction q with
  | nil => simp [termsEval]
  | cons t q ih =>
    rcases t with ⟨f,b⟩
    simp [termsEval, ih, mul_add, tripleExponent_add, MvPolynomial.monomial_mul]

theorem termsEval_mul (p q : List RationalTerm) :
    termsEval (termsMul p q) = termsEval p * termsEval q := by
  induction p with
  | nil => simp [termsMul, termsEval]
  | cons t p ih =>
    rcases t with ⟨e,a⟩
    simp [termsMul, termsEval_append, termsEval_scaled, termsEval, ih, add_mul]

theorem termsEval_pow (p : List RationalTerm) (n : ℕ) :
    termsEval (termsPow p n) = (termsEval p)^n := by
  induction n with
  | zero => simp [termsPow, termsEval, tripleExponent, MvPolynomial.monomial_zero']
  | succ n ih => simp [termsPow, termsEval_mul, ih, pow_succ]

theorem coeff_termsEval (e : ExponentTriple) (p : List RationalTerm) :
    MvPolynomial.coeff (tripleExponent e) (termsEval p) = termsCoeff e p := by
  induction p with
  | nil => simp [termsEval, termsCoeff]
  | cons t p ih =>
    rcases t with ⟨f,a⟩
    simp [termsEval, termsCoeff, MvPolynomial.coeff_monomial,
      tripleExponent_injective.eq_iff, ih, eq_comm]

def coordinateTerms (g : Fin 6 → ℚ) : Fin 3 → List RationalTerm :=
  ![[((1,0,0),1),((0,1,0),g 0),((0,0,1),g 1),((0,0,0),g 2)],
    [((0,1,0),1),((0,0,1),g 3),((0,0,0),g 4)],
    [((0,0,1),1),((0,0,0),g 5)]]

def indexTriple (α : MonomialIndex 4) : ExponentTriple :=
  ((α.val 0).val, (α.val 1).val, (α.val 2).val)

theorem tripleExponent_index (α : MonomialIndex 4) :
    tripleExponent (indexTriple α) = monomialExponent α := by
  ext i
  fin_cases i <;> simp [tripleExponent, indexTriple]

def expansionTerms (g : Fin 6 → ℚ) (μ : MonomialIndex 4) : List RationalTerm :=
  termsMul (termsMul (termsPow (coordinateTerms g 0) (μ.val 0).val)
    (termsPow (coordinateTerms g 1) (μ.val 1).val))
    (termsPow (coordinateTerms g 2) (μ.val 2).val)

def fastEntry (g : Fin 6 → ℚ) (ν μ : MonomialIndex 4) : ℚ :=
  termsCoeff (indexTriple ν) (expansionTerms g μ)

theorem fastEntry_eq (g : Fin 6 → ℚ) (ν μ : MonomialIndex 4) :
    fastEntry g ν μ = rationalEntry g ν μ := by
  rw [fastEntry, ← coeff_termsEval, tripleExponent_index]
  unfold expansionTerms
  rw [termsEval_mul, termsEval_mul, termsEval_pow, termsEval_pow, termsEval_pow]
  unfold rationalEntry
  congr 1
  simp [coordinateTerms, termsEval, tripleExponent, MvPolynomial.monomial_zero',
    ← MvPolynomial.C_mul_X_eq_monomial, add_assoc]

def fastMatrix (m : Model) : Matrix (Fin 34) (Fin 34) ℚ :=
  fun i j => fastEntry (modelStatesQ m (literalRows m i).1)
    (literalRows m i).2 (inputIndex j)

theorem fastMatrix_eq (m : Model) : fastMatrix m = rationalMatrix m := by
  funext i j
  simp only [fastMatrix, rationalMatrix, inputEquiv_apply]
  exact fastEntry_eq _ _ _


/-! Bounded-depth coefficient evaluation. Each input degree is at most four;
its factors each have at most four monomial terms. -/
abbrev tripleLE (e f : ExponentTriple) : Prop :=
  e.1 ≤ f.1 ∧ e.2.1 ≤ f.2.1 ∧ e.2.2 ≤ f.2.2

def subtractTriple (e f : ExponentTriple) : ExponentTriple :=
  (e.1 - f.1, e.2.1 - f.2.1, e.2.2 - f.2.2)

theorem tripleExponent_le (e f : ExponentTriple) :
    tripleExponent e ≤ tripleExponent f ↔ tripleLE e f := by
  constructor
  · intro h
    exact ⟨by simpa [tripleExponent] using h 0,
      by simpa [tripleExponent] using h 1,
      by simpa [tripleExponent] using h 2⟩
  · rintro ⟨h0,h1,h2⟩ i
    fin_cases i
    · simpa [tripleExponent] using h0
    · simpa [tripleExponent] using h1
    · simpa [tripleExponent] using h2

theorem tripleExponent_subtract (e f : ExponentTriple) :
    tripleExponent (subtractTriple e f) = tripleExponent e - tripleExponent f := by
  ext i
  fin_cases i <;> simp [tripleExponent, subtractTriple]

theorem tripleExponent_eq_zero (e : ExponentTriple) :
    tripleExponent e = 0 ↔ e = (0,0,0) := by
  have h0 : tripleExponent (0,0,0) = 0 := by simp [tripleExponent]
  rw [← h0, tripleExponent_injective.eq_iff]

def stepCoeff : List RationalTerm → (ExponentTriple → ℚ) → ExponentTriple → ℚ
  | [], _, _ => 0
  | (f,a) :: p, q, e =>
      (if tripleLE f e then a * q (subtractTriple e f) else 0) + stepCoeff p q e

noncomputable def factorProduct : List (List RationalTerm) → MvPolynomial (Fin 3) ℚ
  | [] => 1
  | p :: ps => termsEval p * factorProduct ps

def treeCoeff : List (List RationalTerm) → ExponentTriple → ℚ
  | [], e => if e = (0,0,0) then 1 else 0
  | p :: ps, e => stepCoeff p (treeCoeff ps) e

theorem coeff_step (p : List RationalTerm) (q : MvPolynomial (Fin 3) ℚ)
    (e : ExponentTriple) :
    MvPolynomial.coeff (tripleExponent e) (termsEval p * q) =
      stepCoeff p (fun f => MvPolynomial.coeff (tripleExponent f) q) e := by
  classical
  induction p with
  | nil => simp [termsEval, stepCoeff]
  | cons t p ih =>
    rcases t with ⟨f,a⟩
    rw [termsEval, add_mul, MvPolynomial.coeff_add,
      MvPolynomial.coeff_monomial_mul', ih]
    simp only [stepCoeff, tripleExponent_le, ← tripleExponent_subtract]

theorem coeff_factorProduct (ps : List (List RationalTerm)) (e : ExponentTriple) :
    MvPolynomial.coeff (tripleExponent e) (factorProduct ps) = treeCoeff ps e := by
  induction ps generalizing e with
  | nil =>
    have hz : (0 : Fin 3 →₀ ℕ) = tripleExponent e ↔ e = (0,0,0) := by
      rw [eq_comm, tripleExponent_eq_zero]
    simp only [factorProduct, treeCoeff, MvPolynomial.coeff_one, hz]
  | cons p ps ih =>
    rw [factorProduct, coeff_step]
    simp only [ih, treeCoeff]

theorem factorProduct_append (ps qs : List (List RationalTerm)) :
    factorProduct (ps ++ qs) = factorProduct ps * factorProduct qs := by
  induction ps with
  | nil => simp [factorProduct]
  | cons p ps ih => simp [factorProduct, ih, mul_assoc]

theorem factorProduct_replicate (p : List RationalTerm) (n : ℕ) :
    factorProduct (List.replicate n p) = (termsEval p)^n := by
  induction n with
  | zero => simp [factorProduct]
  | succ n ih => simp [List.replicate_succ, factorProduct, ih, pow_succ']

def factorLists (g : Fin 6 → ℚ) (μ : MonomialIndex 4) : List (List RationalTerm) :=
  List.replicate (μ.val 0).val (coordinateTerms g 0) ++
    List.replicate (μ.val 1).val (coordinateTerms g 1) ++
      List.replicate (μ.val 2).val (coordinateTerms g 2)

def treeEntry (g : Fin 6 → ℚ) (ν μ : MonomialIndex 4) : ℚ :=
  treeCoeff (factorLists g μ) (indexTriple ν)

theorem treeEntry_eq (g : Fin 6 → ℚ) (ν μ : MonomialIndex 4) :
    treeEntry g ν μ = rationalEntry g ν μ := by
  rw [treeEntry, ← coeff_factorProduct, tripleExponent_index]
  simp only [factorLists, factorProduct_append, factorProduct_replicate]
  unfold rationalEntry
  congr 1
  simp [coordinateTerms, termsEval, tripleExponent, MvPolynomial.monomial_zero',
    ← MvPolynomial.C_mul_X_eq_monomial, add_assoc, mul_assoc]

def treeMatrix (m : Model) : Matrix (Fin 34) (Fin 34) ℚ :=
  fun i j => treeEntry (modelStatesQ m (literalRows m i).1)
    (literalRows m i).2 (inputIndex j)

theorem treeMatrix_eq (m : Model) : treeMatrix m = rationalMatrix m := by
  funext i j
  simp only [treeMatrix, rationalMatrix, inputEquiv_apply]
  exact treeEntry_eq _ _ _

end PaperII.DChart

/- From PortfolioSlopesPLU.lean -/

/-! Soundness of finite rational PLU determinant certificates. -/
open scoped BigOperators
namespace PaperII.DChart
open PaperI

theorem abs_det_of_plu {n : ℕ} (M L U : Matrix (Fin n) (Fin n) ℚ)
    (σ : Equiv.Perm (Fin n))
    (h : M.submatrix σ id = L * U)
    (hL : ∀ i j, i < j → L i j = 0)
    (hLd : ∀ i, L i i = 1)
    (hU : ∀ i j, j < i → U i j = 0) :
    |M.det| = |∏ i : Fin n, U i i| := by
  have hlt : L.BlockTriangular OrderDual.toDual := fun i j hij => hL i j hij
  have hut : U.BlockTriangular id := fun i j hij => hU i j hij
  have hl : L.det = 1 := by
    rw [Matrix.det_of_lowerTriangular L hlt]
    simp only [hLd, Finset.prod_const_one]
  have hu : U.det = ∏ i : Fin n, U i i := Matrix.det_of_upperTriangular hut
  have hp := Matrix.abs_det_submatrix_equiv_equiv σ (Equiv.refl (Fin n)) M
  change |(M.submatrix σ id).det| = |M.det| at hp
  rw [h, Matrix.det_mul, hl, one_mul, hu] at hp
  exact hp.symm

theorem abs_det_cast_of_rational {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hcast : M.map (Rat.castHom ℝ) = A)
    (q : ℚ) (h : |M.det| = q) : |A.det| = (q : ℝ) := by
  rw [← hcast]
  simp only [Rat.coe_castHom]
  rw [← Rat.cast_det]
  exact_mod_cast h

theorem actual_abs_det_of_rational (m : Model) (q : ℚ)
    (h : |(rationalMatrix m).det| = q) :
    |(minorMatrix m (modelStates m)).det| = (q : ℝ) :=
  abs_det_cast_of_rational (rationalMatrix m) (minorMatrix m (modelStates m))
    (rationalMatrix_cast m) q h

end PaperII.DChart


#print axioms PaperII.DChart.rowExponentSums
#print axioms PaperII.DChart.treeMatrix_eq
#print axioms PaperII.DChart.minorMatrix_actual_entry
#print axioms PaperII.DChart.inputIndex_bijective
#print axioms PaperII.DChart.literalRows_injective
