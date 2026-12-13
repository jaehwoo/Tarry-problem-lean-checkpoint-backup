import PaperILean.GaussAtlasRetainedActual

/-! Convert the fixed reference monomial basis back to the original complete
coefficient gauge before removing the four physical constraints. -/

noncomputable section
namespace PaperI.GaussAtlas

open Matrix StrongAtlas StrongAtlasActualConstantColumn
open StrongAtlasFixedQuotientInterfaces (nonconstantIndexEquiv zeroIndex)
open scoped BigOperators

def retainedCoefficientGauge (k : ℕ) (w : Bool) : RetainedRows k w ≃ NonconstantIndex k :=
  (retainedRowsEquiv k w).trans (nonconstantIndexEquiv k)

def actualGaussOutput (k m : ℕ) (w : Bool) (d : GaussData (2*k)) :
    NonconstantCoefficients k → RetainedRows k w → ℝ :=
  gaussAtlas k m w (selectedPhysicalGraph k (m-1)) (selectedGaussInverse k (m-1))
    (fixedGaussSeed k (2*k) d) (fixedGaussReference (2*k) d)

def actualGaussStandardJacobian (k m : ℕ) (w : Bool) (a : NonconstantCoefficients k) (d : GaussData (2*k)) :
    Matrix (RetainedRows k w) (NonconstantIndex k) ℝ :=
  fun r c => fderiv ℝ (actualGaussOutput k m w d) a (Pi.single c 1) r

def referenceParentInputMatrix (k : ℕ) (w : Bool) (G : Tangent ≃L[ℝ] Tangent) :
    Matrix (RetainedRows k w) (RetainedRows k w) ℝ :=
  fun r c => referenceBasis k G (constantGaussGauge k w c.val) (retainedCoefficientGauge k w r).val

private theorem finite_linear_change_columns {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (e : J ≃ I) (F : (I → ℝ) →L[ℝ] (J → ℝ)) (V : J → I → ℝ) :
    (Matrix.of fun r c : J => F (V c) r) =
      (Matrix.of fun r c : J => F (Pi.single (e c) (1:ℝ)) r) *
        (Matrix.of fun r c : J => V c (e r)) := by
  classical
  ext r c
  let R := V c
  have hR : R = ∑ b : J, R (e b) • (Pi.single (e b) (1:ℝ) : I → ℝ) := by
    rw [e.sum_comp (fun b : I => R b • (Pi.single b (1:ℝ) : I → ℝ))]
    funext i
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,mul_ite]
  rw [Matrix.mul_apply]
  change F R r = ∑ b : J, F (Pi.single (e b) 1) r * R (e b)
  conv_lhs => rw [hR,map_sum]
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem actualGaussStandardJacobian_factor (k m : ℕ) (w : Bool) (a : NonconstantCoefficients k)
    (d : GaussData (2*k)) (G : Tangent ≃L[ℝ] Tangent) :
    actualReducedReferenceJacobian k m w a d G =
      (actualGaussStandardJacobian k m w a d).submatrix id (retainedCoefficientGauge k w) *
        referenceParentInputMatrix k w G :=
  finite_linear_change_columns (retainedCoefficientGauge k w)
    (fderiv ℝ (actualGaussOutput k m w d) a)
    (fun c => dropConstant k (referenceBasis k G (constantGaussGauge k w c.val)))

theorem determinant_abs_entry_bound (I : Type) [Fintype I] [DecidableEq I] :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ d : ℕ,
    ∀ (A : Matrix I I ℝ) (H : ℝ), 1 ≤ H → (∀ i j, |A i j| ≤ H) →
      |A.det| ≤ 1+C*(H+1)^(d+1) := by
  obtain ⟨C,hC,d,h⟩ := determinant_entry_lipschitz I
  refine ⟨C,hC,d,?_⟩
  intro A H hH hb
  have hB (i j : I) : |(1 : Matrix I I ℝ) i j| ≤ 1 := by
    by_cases h : i=j <;> simp [Matrix.one_apply,h]
  have he (i j : I) : |A i j-(1 : Matrix I I ℝ) i j| ≤ H+1 := (abs_sub _ _).trans (by linarith [hb i j,hB i j])
  have hh := h A 1 (H+1) (H+1) (by linarith) (by positivity)
    (fun i j => (hb i j).trans (by linarith)) (fun i j => (hB i j).trans (by linarith)) he
  rw [Matrix.det_one,mul_assoc,← pow_succ] at hh
  have ht := abs_sub_abs_le_abs_sub A.det 1
  rw [abs_one] at ht
  linarith only [hh,ht]

theorem actualGaussStandardJacobian_bound_from_reference (k : ℕ) (w : Bool) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ e : ℕ,
    ∀ (m : ℕ) (a : NonconstantCoefficients k) (d : GaussData (2*k)) (G : Tangent ≃L[ℝ] Tangent) (H δ : ℝ),
      1 ≤ H → (∀ c, ‖referenceBasis k G c‖ ≤ H) → δ ≤ |(actualReducedReferenceJacobian k m w a d G).det| →
        δ/(1+C*(H+1)^(e+1)) ≤
          |atlasDet (retainedCoefficientGauge k w) (actualGaussStandardJacobian k m w a d)| := by
  obtain ⟨C,hC,e,h⟩ := determinant_abs_entry_bound (RetainedRows k w)
  refine ⟨C,hC,e,?_⟩
  intro m a d G H δ hH hG hδ
  let B := referenceParentInputMatrix k w G
  have hb (r c : RetainedRows k w) : |B r c| ≤ H := by
    have hh := norm_le_pi_norm (referenceBasis k G (constantGaussGauge k w c.val))
      (retainedCoefficientGauge k w r).val
    exact (by simpa only [B,referenceParentInputMatrix,Real.norm_eq_abs] using hh :
      |B r c| ≤ ‖referenceBasis k G (constantGaussGauge k w c.val)‖).trans (hG _)
  have hB := h B H hH hb
  rw [actualGaussStandardJacobian_factor,Matrix.det_mul,abs_mul] at hδ
  apply (div_le_iff₀ (by positivity : 0<1+C*(H+1)^(e+1))).mpr
  exact hδ.trans (mul_le_mul_of_nonneg_left hB (abs_nonneg _))

end PaperI.GaussAtlas
