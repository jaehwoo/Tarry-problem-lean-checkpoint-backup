import PaperILean.Nov17GaussReferenceConditions
import PaperILean.StrongAtlasActualJetPolynomial

noncomputable section
namespace PaperI.GaussAtlas

open MvPolynomial StrongAtlas StrongAtlasActualConstantColumn
open IteratedNormalFiltrationBasis (FullIndex fullPolynomial)
open scoped BigOperators

private abbrev MatrixParams := Fin 2 × Fin 2
private abbrev FormalPullback := MvPolynomial (Fin 3) (MvPolynomial MatrixParams ℝ)
private abbrev tangentAxis (i : Fin 2) : Tangent := Pi.single i 1

private def referenceMatrixParams (F : Tangent →L[ℝ] Tangent) : MatrixParams → ℝ :=
  fun ij => F (tangentAxis ij.2) ij.1

private def referenceFormalCoord (i : Fin 2) : FormalPullback :=
  C (X (i,0)) * X 1 + C (X (i,1)) * X 2

private def referenceFormalBasis {k : ℕ} (c : FullIndex k) : FormalPullback :=
  X 0^(c.val 0)*referenceFormalCoord 0^(c.val 1)*referenceFormalCoord 1^(c.val 2)

private theorem referenceFormal_specialize (k : ℕ) (F : Tangent →L[ℝ] Tangent) (c : FullIndex k) :
    map (eval (referenceMatrixParams F)) (referenceFormalBasis c) =
      referencePolynomial F (fullPolynomial k (Pi.single c 1)).val := by
  apply MvPolynomial.funext
  intro x
  rw [referencePolynomial_eval,fullPolynomial_single]
  have ha : (![x 1,x 2] : Tangent) = x 1 • tangentAxis 0 + x 2 • tangentAxis 1 := by
    ext j
    fin_cases j <;> simp
  have hc (j : Fin 2) :
      F ![x 1,x 2] j = F (tangentAxis 0) j*x 1 + F (tangentAxis 1) j*x 2 := by
    rw [ha]
    simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  simp only [referenceFormalBasis,referenceFormalCoord,referenceMatrixParams,
    QuadraticGridRestriction.sourceMonomial,pointInReference,map_add,map_mul,map_pow,
    MvPolynomial.map_X,MvPolynomial.map_C,eval_C,eval_X,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,hc]
  rfl

private theorem coeff_read_full (k : ℕ) (a : FullCoefficients k) (j : FullIndex k) :
    coeff (Finsupp.equivFunOnFinite.symm j.val) (fullPolynomial k a).val = a j := by
  classical
  rw [fullPolynomial_monomial_sum,coeff_sum]
  have he (e : FullIndex k) :
      Finsupp.equivFunOnFinite.symm e.val = Finsupp.equivFunOnFinite.symm j.val ↔ e=j := by
    rw [Equiv.apply_eq_iff_eq,Subtype.val_inj]
  simp [coeff_monomial,he,Finset.sum_ite_eq']

private theorem reference_basis_formula (k : ℕ) (G : Tangent ≃L[ℝ] Tangent) (i j : FullIndex k) :
    referenceBasis k G i j =
      eval (referenceMatrixParams (G.symm : Tangent →L[ℝ] Tangent))
        (coeff (Finsupp.equivFunOnFinite.symm j.val) (referenceFormalBasis i)) := by
  have he := fullPolynomial_referenceFullMap k (G.symm : Tangent →L[ℝ] Tangent) (Pi.single i 1)
  change (fullPolynomial k (referenceBasis k G i)).val =
    referencePolynomial (G.symm : Tangent →L[ℝ] Tangent) (fullPolynomial k (Pi.single i 1)).val at he
  rw [← referenceFormal_specialize] at he
  rw [← coeff_read_full k (referenceBasis k G i) j, he, coeff_map]
private theorem params_norm (F : Tangent →L[ℝ] Tangent) :
    ‖referenceMatrixParams F‖≤‖F‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro ij
  have haxis : ‖tangentAxis ij.2‖≤1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    simp only [Pi.single_apply]
    split <;> norm_num
  exact (norm_le_pi_norm (F (tangentAxis ij.2)) ij.1).trans
    ((F.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_left haxis (norm_nonneg F)))

/-- All reference monomials share a degree-controlled coefficient bound. -/
theorem referenceBasis_polynomial_envelope (k : ℕ) :
    ∃ C : ℝ, 1≤C ∧ ∃ d : ℕ, ∀ H : ℝ, 1≤H →
      ∀ G : Tangent ≃L[ℝ] Tangent, ‖(G.symm : Tangent →L[ℝ] Tangent)‖≤H →
        ∀ i : FullIndex k, ‖referenceBasis k G i‖≤C*H^d := by
  classical
  let a (q : FullIndex k × FullIndex k) :=
    coeff (Finsupp.equivFunOnFinite.symm q.2.val) (referenceFormalBasis q.1)
  choose C hC d h using fun q : FullIndex k × FullIndex k => evaluation_JetLE 0 (a q)
  let C₀ := 1+∑ q, C q
  let d₀ := ∑ q, d q
  have hC₀ : 1≤C₀ := le_add_of_nonneg_right (Finset.sum_nonneg (fun q _ => zero_le_one.trans (hC q)))
  refine ⟨C₀,hC₀,d₀,fun H hH G hG i => ?_⟩
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  let q := (i,j)
  rw [reference_basis_formula]
  have hj := h q H hH _ ((params_norm _).trans hG) 0 (by rfl)
  have hj' : ‖eval (referenceMatrixParams (G.symm : Tangent →L[ℝ] Tangent)) (a q)‖≤C q*H^d q := by
    simpa only [norm_iteratedFDeriv_zero] using hj
  refine hj'.trans (mul_le_mul ?_ (pow_le_pow_right₀ hH ?_) (by positivity) (by positivity))
  · have hsum : C q ≤ ∑ r, C r :=
      Finset.single_le_sum (fun r _ => zero_le_one.trans (hC r)) (Finset.mem_univ q)
    exact hsum.trans (le_add_of_nonneg_left zero_le_one)
  · exact Finset.single_le_sum (fun r _ => Nat.zero_le (d r)) (Finset.mem_univ q)

end PaperI.GaussAtlas
