import SXVNat

/-! II1455–1457 and I1683. Rational entries of the original unipotent
affine substitution, before passing to scaled integer coefficients. -/
open PaperI PaperII.SVChart
namespace PaperII.Finite78
variable {k : ℕ}
noncomputable local instance (m : ℕ) : DecidableEq (MonomialIndex m) := Classical.decEq _

/-- Literal multinomial coefficient of the three substituted coordinates. -/
noncomputable def rationalEntry (g : Fin 6 → ℚ) (ν μ : MonomialIndex k) : ℚ :=
  MvPolynomial.coeff (monomialExponent ν)
    (((MvPolynomial.X 0 + MvPolynomial.C (g 0) * MvPolynomial.X 1 +
        MvPolynomial.C (g 1) * MvPolynomial.X 2 + MvPolynomial.C (g 2)) ^
      (μ.val 0).val) *
    ((MvPolynomial.X 1 + MvPolynomial.C (g 3) * MvPolynomial.X 2 +
        MvPolynomial.C (g 4)) ^ (μ.val 1).val) *
    ((MvPolynomial.X 2 + MvPolynomial.C (g 5)) ^ (μ.val 2).val))

theorem source_entry_eq_pullback (g : Fin 6 → ℝ) (ν μ : MonomialIndex k) :
    SamplingScaling.entry k (SamplingScaling.sourceShift g)
      (SamplingScaling.sourceLinear g) ν μ =
      originalUpperCoefficientPullback (Pi.single μ 1) g ν := by
  simpa only [originalUpperCoefficientPullback, SamplingScaling.sourceShift,
    SamplingScaling.sourceLinear, originalUpperLinearMatrix] using
    SamplingScaling.entry_eq_coefficientMap (k := k)
      (SamplingScaling.sourceShift g) (SamplingScaling.sourceLinear g) ν μ

theorem rationalEntry_cast (g : Fin 6 → ℚ) (ν μ : MonomialIndex k) :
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

theorem rationalEntry_cast_entry (g : Fin 6 → ℚ) (ν μ : MonomialIndex k) :
    (rationalEntry g ν μ : ℝ) =
      SamplingScaling.entry k (SamplingScaling.sourceShift (fun j => (g j : ℝ)))
        (SamplingScaling.sourceLinear (fun j => (g j : ℝ))) ν μ :=
  (rationalEntry_cast g ν μ).trans (source_entry_eq_pullback _ ν μ).symm

def indexTriple (α : MonomialIndex k) : ExponentTriple :=
  ((α.val 0).val, (α.val 1).val, (α.val 2).val)

theorem tripleExponent_index (α : MonomialIndex k) :
    tripleExponent (indexTriple α) = monomialExponent α := by
  ext i
  fin_cases i <;> simp [tripleExponent, indexTriple]

def factorLists (g : Fin 6 → ℚ) (μ : MonomialIndex k) : List (List RationalTerm) :=
  List.replicate (μ.val 0).val (coordinateTerms g 0) ++
    List.replicate (μ.val 1).val (coordinateTerms g 1) ++
      List.replicate (μ.val 2).val (coordinateTerms g 2)

def treeEntry (g : Fin 6 → ℚ) (ν μ : MonomialIndex k) : ℚ :=
  treeCoeff (factorLists g μ) (indexTriple ν)

theorem treeEntry_eq (g : Fin 6 → ℚ) (ν μ : MonomialIndex k) :
    treeEntry g ν μ = rationalEntry g ν μ := by
  rw [treeEntry, ← coeff_factorProduct, tripleExponent_index]
  simp only [factorLists, factorProduct_append, factorProduct_replicate]
  unfold rationalEntry
  congr 1
  simp [coordinateTerms, termsEval, tripleExponent, MvPolynomial.monomial_zero',
    ← MvPolynomial.C_mul_X_eq_monomial, add_assoc, mul_assoc]

def nFactors (g : Fin 6 → ℕ) (μ : MonomialIndex k) : List (List NTerm) :=
  List.replicate (μ.val 0).val [((1,0,0),6),((0,1,0),g 0),((0,0,1),g 1),((0,0,0),g 2)] ++
    List.replicate (μ.val 1).val [((0,1,0),6),((0,0,1),g 3),((0,0,0),g 4)] ++
    List.replicate (μ.val 2).val [((0,0,1),6),((0,0,0),g 5)]

theorem nFactors_eq (g : Fin 6 → ℕ) (μ : MonomialIndex k) :
    (nFactors g μ).map (List.map down) = factorLists (unscale g) μ := by
  norm_num [nFactors,factorLists,down,coordinateTerms,unscale]
  exact Or.inr rfl

#print axioms source_entry_eq_pullback
#print axioms rationalEntry_cast
#print axioms rationalEntry_cast_entry
#print axioms tripleExponent_index
#print axioms treeEntry_eq
#print axioms nFactors_eq
end PaperII.Finite78
