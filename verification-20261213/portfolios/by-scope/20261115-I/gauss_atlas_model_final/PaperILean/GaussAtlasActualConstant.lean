import PaperILean.GaussAtlasRootSelection
import PaperILean.GaussAtlasLocal

/-! The global constant acts only on the omitted parent row of the actual
Gauss atlas, with the selected normal graph and Gauss inverse both retained. -/

noncomputable section
namespace PaperI.GaussAtlas

open StrongAtlas StrongAtlasActualConstantColumn StrongAtlasFixedQuotientInterfaces NormalFiltrationComplete
open IteratedNormalFiltrationBasis (fullCoefficientEquiv fullPolynomial)

private abbrev constantInput (k : ℕ) : FullCoefficients k := Pi.single (zeroIndex k) 1
private abbrev constantOutput (k : ℕ) (w : Bool) : Rows k → ℝ := Pi.single (constantRow k w) 1

private theorem nearestZeroRoot_eq_of_equations {E : Type} (g : E × ℝ → ℝ) (p q : E)
    (h : ∀ x : ℝ, g (p,x) = g (q,x)) : nearestZeroRoot g p = nearestZeroRoot g q := by
  classical
  change (if hp : ∃ x : ℝ, g (p,x) = 0 ∧ ∀ y : ℝ, g (p,y) = 0 → |x| ≤ |y| then
    hp.choose else 0) =
    (if hq : ∃ x : ℝ, g (q,x) = 0 ∧ ∀ y : ℝ, g (q,y) = 0 → |x| ≤ |y| then
      hq.choose else 0)
  simp only [h]

/-- Adding a global constant leaves the whole selected positive-order graph
unchanged, including at the coefficients used for off-slice differentiation. -/
theorem selectedPhysicalGraph_add_constant {k n : ℕ} (hn : n ≠ 0) (F : FullCoefficients k)
    (t : ℝ) (v : Tangent) :
    selectedPhysicalGraph k n (F + t • constantInput k,v) = selectedPhysicalGraph k n (F,v) := by
  apply nearestZeroRoot_eq_of_equations
  intro x
  unfold normalEquation
  simpa only [hn, if_false, add_zero] using normalValue_add_axis k F t n ![x,v 0,v 1]

/-- The inverse changes with the parent phase in general. On the global
constant line its defining physical Gauss equation is identical. -/
theorem selectedGaussInverse_add_constant {k n : ℕ} (hn : n ≠ 0) (F : FullCoefficients k)
    (t : ℝ) (v : Tangent) :
    selectedGaussInverse k n (F + t • constantInput k,v) = selectedGaussInverse k n (F,v) := by
  apply nearestZeroRoot_eq_of_equations
  intro x
  have hC : (fun u : Tangent => selectedPhysicalGraph k n (F + t • constantInput k,u)) =
      fun u => selectedPhysicalGraph k n (F,u) := funext (selectedPhysicalGraph_add_constant hn F t)
  unfold gaussEquation graphDy
  rw [hC]

private theorem row_eq_constant_of_order_pair {k : ℕ} (w : Bool) (a : Rows k)
    (hr : a.1.val = 0) (hp : rowPair w a = (0,0)) : a = constantRow k w := by
  have hOrder : a.1 = 0 := Fin.ext hr
  cases w
  · rcases a with ⟨r,i,j⟩
    change r = 0 at hOrder
    subst r
    have hi : i = 0 := Fin.ext (congrArg Prod.fst hp)
    have hj : j = 0 := Fin.ext (congrArg Prod.snd hp)
    subst i
    subst j
    rfl
  · apply (weightedRowEquiv k).injective
    change (weightedRowEquiv k) a = (weightedRowEquiv k) ((weightedRowEquiv k).symm _)
    rw [Equiv.apply_symm_apply]
    have he : ((weightedRowEquiv k) a).1 = 0 := hOrder
    have hPair : ((weightedRowEquiv k) a).2.val = (0,0) := hp
    generalize eq : (weightedRowEquiv k) a = b at he hPair ⊢
    rcases b with ⟨r,u⟩
    change r = 0 at he
    subst r
    exact congrArg (Sigma.mk 0) (Subtype.ext hPair)

private theorem rowGerm_add_constant {k m : ℕ} (hm : 2 ≤ m)
    (ψ : Tangent → Tangent) (G : Tangent →L[ℝ] Tangent) (a : Rows k)
    (F : FullCoefficients k) (t : ℝ) (u : Tangent) :
    rowGerm m (selectedPhysicalGraph k (m-1)) (selectedGaussInverse k (m-1)) ψ G a
      (F + t • constantInput k,u) =
    rowGerm m (selectedPhysicalGraph k (m-1)) (selectedGaussInverse k (m-1)) ψ G a (F,u) +
      if a.1.val = 0 then t else 0 := by
  have hn : m-1 ≠ 0 := by omega
  by_cases h : a.1.val = m-1
  · have ha : a.1.val ≠ 0 := h ▸ hn
    simp only [rowGerm,if_pos h,graphInReference,if_neg ha,add_zero]
    exact selectedPhysicalGraph_add_constant hn F t (G u)
  · simp only [rowGerm,if_neg h,gaussScalarInSeed,physicalScalar,graphPhysicalPoint]
    have hSec : sectionGaussY (selectedGaussInverse k (m-1)) (F + t • constantInput k) (ψ u) =
        sectionGaussY (selectedGaussInverse k (m-1)) F (ψ u) := by
      simp only [sectionGaussY,selectedGaussInverse_add_constant hn]
    rw [hSec,selectedPhysicalGraph_add_constant hn]
    exact normalValue_add_axis k F t a.1.val _

/-- Exact translation of the single parent-constant output for both row
lists. The strip map and physical graph reference are fixed. -/
theorem fullGaussAtlas_add_constant {k m : ℕ} (hm : 2 ≤ m) (w : Bool)
    (ψ : Tangent → Tangent) (G : Tangent →L[ℝ] Tangent) (F : FullCoefficients k) (t : ℝ) :
    fullGaussAtlas k m w (selectedPhysicalGraph k (m-1)) (selectedGaussInverse k (m-1)) ψ G
      (F + t • constantInput k) =
    fullGaussAtlas k m w (selectedPhysicalGraph k (m-1)) (selectedGaussInverse k (m-1)) ψ G F +
      t • constantOutput k w := by
  classical
  funext a
  have hGerm := funext (rowGerm_add_constant hm ψ G a F t)
  unfold fullGaussAtlas
  rw [hGerm,spatialTaylorCoeff_add_const]
  have hRow : a = constantRow k w ↔ a.1.val = 0 ∧ rowPair w a = (0,0) := by
    refine ⟨?_,fun h => row_eq_constant_of_order_pair w a h.1 h.2⟩
    rintro rfl
    exact ⟨congrArg Fin.val (constantRow_order k w),constantRow_pair k w⟩
  by_cases h : a = constantRow k w
  · subst a
    rw [constantRow_pair]
    simp only [constantRow_order,constantRow_pair,Fin.val_zero,if_true,Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,
      smul_eq_mul,mul_one,and_self]
  · by_cases ha : a.1.val = 0
    · have hPair : ¬ ((rowPair w a).1 = 0 ∧ (rowPair w a).2 = 0) := by
        intro hp
        exact h (hRow.mpr ⟨ha,Prod.ext hp.1 hp.2⟩)
      simp only [hPair,if_false,add_zero,Pi.add_apply,Pi.smul_apply,Pi.single_eq_of_ne h,
        smul_eq_mul,mul_zero]
    · simp only [ha,if_false,ite_self,add_zero,Pi.add_apply,Pi.smul_apply,Pi.single_eq_of_ne h,
        smul_eq_mul,mul_zero]

/-- Actual directional derivative on the full parent-constant line. -/
theorem fullGaussAtlas_constant_hasDerivAt {k m : ℕ} (hm : 2 ≤ m) (w : Bool)
    (ψ : Tangent → Tangent) (G : Tangent →L[ℝ] Tangent) (F : FullCoefficients k) :
    HasDerivAt (fun t : ℝ => fullGaussAtlas k m w
      (selectedPhysicalGraph k (m-1)) (selectedGaussInverse k (m-1)) ψ G
      (F + t • constantInput k)) (constantOutput k w) 0 := by
  rw [funext (fullGaussAtlas_add_constant hm w ψ G F)]
  simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (constantOutput k w)).const_add
    (fullGaussAtlas k m w (selectedPhysicalGraph k (m-1)) (selectedGaussInverse k (m-1)) ψ G F))

/-- The actual full coefficient Jacobian has the exact unit column needed
for deletion of the global constant. -/
theorem actualGaussAtlas_constant_column {k m : ℕ} (hm : 2 ≤ m) (w : Bool)
    (ψ : Tangent → Tangent) (G : Tangent →L[ℝ] Tangent) (F : FullCoefficients k) (a : Rows k)
    (hD : DifferentiableAt ℝ (fullGaussAtlas k m w
      (selectedPhysicalGraph k (m-1)) (selectedGaussInverse k (m-1)) ψ G) F) :
    fderiv ℝ (fun P => fullGaussAtlas k m w
      (selectedPhysicalGraph k (m-1)) (selectedGaussInverse k (m-1)) ψ G P a) F
      (Pi.single (zeroIndex k) (1 : ℝ)) = (Pi.single (constantRow k w) (1 : ℝ) : Rows k → ℝ) a := by
  let T := fullGaussAtlas k m w (selectedPhysicalGraph k (m-1)) (selectedGaussInverse k (m-1)) ψ G
  have hLine : HasDerivAt (fun t : ℝ => F + t • constantInput k) (constantInput k) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (constantInput k)).const_add F)
  have hBase : F + (0 : ℝ) • constantInput k = F := by simp
  have hComp := (hD.hasFDerivAt : HasFDerivAt T (fderiv ℝ T F) F).comp_hasDerivAt_of_eq
    0 hLine hBase.symm
  have hAxis : fderiv ℝ T F (constantInput k) = constantOutput k w :=
    hComp.deriv.symm.trans (fullGaussAtlas_constant_hasDerivAt hm w ψ G F).deriv
  have hEval := (ContinuousLinearMap.proj a : (Rows k → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp F hD.hasFDerivAt
  change fderiv ℝ ((ContinuousLinearMap.proj a : (Rows k → ℝ) →L[ℝ] ℝ) ∘ T) F
    (constantInput k) = constantOutput k w a
  rw [hEval.fderiv]
  exact congrFun hAxis a

private theorem referenceFullEquiv_constant (k : ℕ) (G : Tangent ≃L[ℝ] Tangent) :
    referenceFullEquiv k G (constantInput k) = constantInput k := by
  apply (fullCoefficientEquiv k).symm.injective
  apply Subtype.ext
  change (fullPolynomial k (referenceFullEquiv k G (constantInput k))).val =
    (fullPolynomial k (constantInput k)).val
  apply MvPolynomial.funext
  intro x
  have hConst (v : Fin 3 → ℝ) : normalValue k (constantInput k) 0 v = 1 := by
    have hZero : normalValue k 0 0 v = 0 := by
      change MvPolynomial.eval v (fullPolynomial k 0).val = 0
      simp [fullPolynomial]
    simpa only [zero_add,one_smul,if_pos rfl,hZero] using normalValue_add_axis k 0 1 0 v
  have h := (referenceFullEquiv_normal k 0 G (constantInput k) x).trans
    ((hConst _).trans (hConst x).symm)
  exact h

/-- The reference substitution preserves the literal constant direction. -/
theorem referenceFullEquiv_symm_constant (k : ℕ) (G : Tangent ≃L[ℝ] Tangent) :
    (referenceFullEquiv k G).symm (Pi.single (zeroIndex k) (1 : ℝ)) =
      Pi.single (zeroIndex k) (1 : ℝ) :=
  (referenceFullEquiv k G).symm_apply_eq.mpr (referenceFullEquiv_constant k G).symm

/-- The unit column survives in the fixed compatible reference basis. -/
theorem actualGaussAtlas_reference_constant_column {k m : ℕ} (hm : 2 ≤ m) (w : Bool)
    (ψ : Tangent → Tangent) (G : Tangent ≃L[ℝ] Tangent) (F : FullCoefficients k) (a : Rows k)
    (hD : DifferentiableAt ℝ (fullGaussAtlas k m w
      (selectedPhysicalGraph k (m-1)) (selectedGaussInverse k (m-1)) ψ G) F) :
    fullGaussJacobian k m w (selectedPhysicalGraph k (m-1)) (selectedGaussInverse k (m-1)) ψ G F
      a (zeroIndex k) = (Pi.single (constantRow k w) (1 : ℝ) : Rows k → ℝ) a := by
  unfold fullGaussJacobian
  rw [referenceFullEquiv_symm_constant]
  exact actualGaussAtlas_constant_column hm w ψ G F a hD

end PaperI.GaussAtlas
