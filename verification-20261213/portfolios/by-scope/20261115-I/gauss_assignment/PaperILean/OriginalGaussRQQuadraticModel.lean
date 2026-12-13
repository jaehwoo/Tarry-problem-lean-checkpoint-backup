import PaperILean.OriginalGaussRQFamilyApplication
import PaperILean.OriginalFullParentCoreModelFormula
import PaperILean.OriginalQuadraticGaussCoefficients

/-! The original quadratic comparator formula of I700, with the complete
profile and two original linear tangential coefficients. The stopped window
may contain all original model-box tests and numerical conditioning data. -/
noncomputable section
namespace PaperI
open Set FirstOrder FullParentCore
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

def gaussQuadraticInvariant (v : Fin 7 → ℝ) (x : PhysicalSpace) : ℝ :=
  x 0 - v 0/2*(x 1)^2 - v 1*(x 1)*(x 2) - v 2/2*(x 2)^2 - v 3*x 1 - v 4*x 2

def IsGaussQuadraticComparator {k : ℕ} (F : CoefficientSpace k) (v : Fin 7 → ℝ) : Prop :=
  ∀ x : PhysicalSpace, phase F x = polyProfile F (gaussQuadraticInvariant v x) + v 5*x 1+v 6*x 2

theorem isGaussQuadraticComparator_exact {k : ℕ} (F : CoefficientSpace k) (v : Fin 7 → ℝ) :
    IsGaussQuadraticComparator F v ↔
    ∃ (f : ℝ → ℝ) (K : ℝ), ∀ x : PhysicalSpace,
      phase F x = f (gaussQuadraticInvariant v x) + v 5*x 1+v 6*x 2+K := by
  constructor
  · intro h
    exact ⟨polyProfile F,0,fun x => by simpa only [add_zero] using h x⟩
  · rintro ⟨f,K,h⟩ x
    have h0 (t : ℝ) : polyProfile F t = f t+K := by
      simpa [polyProfile,gaussQuadraticInvariant] using h (![t,0,0] : PhysicalSpace)
    rw [h0,h]
    ring

theorem gauss_actual_normalized_quadratic_comparator {k : ℕ}
    (F : CoefficientSpace k) (f : ℝ → ℝ) (r b v t w η lam mu K : ℝ) (hr : r ≠ 0)
    (hF : ∀ x : PhysicalSpace, phase F x = f (originalQuadraticInvariant r b v t w x) + lam*x 1+mu*x 2+K)
    (a : OriginalGaussPlane) :
    IsGaussQuadraticComparator (originalUpperCoefficientPullback F (originalQuadraticGaussFrame r b v t w η a))
      ![r,0,originalQuadraticSchur r b v,0,0,lam,mu-lam*b/r] := by
  apply (isGaussQuadraticComparator_exact _ _).mpr
  refine ⟨fun z => f (η+z),-f η,?_⟩
  intro x
  rw [originalQuadraticGaussFrame_normalized_phase F f r b v t w η lam mu K hr hF]
  have hI : gaussQuadraticInvariant ![r,0,originalQuadraticSchur r b v,0,0,lam,mu-lam*b/r] x =
      x 0-r/2*(x 1)^2-originalQuadraticSchur r b v/2*(x 2)^2 := by
    simp [gaussQuadraticInvariant]
  rw [hI]
  change f (η + x 0-r/2*(x 1)^2-originalQuadraticSchur r b v/2*(x 2)^2)-f η +
    lam*x 1+(mu-lam*b/r)*x 2 = f (η+(x 0-r/2*(x 1)^2-originalQuadraticSchur r b v/2*(x 2)^2)) +
      lam*x 1+(mu-lam*b/r)*x 2 + -f η
  rw [show η + x 0-r/2*(x 1)^2-originalQuadraticSchur r b v/2*(x 2)^2 =
    η+(x 0-r/2*(x 1)^2-originalQuadraticSchur r b v/2*(x 2)^2) by ring]
  ring

theorem isGaussQuadraticComparator_definable {α : Type*} [Finite α] {k : ℕ}
    (F : MonomialIndex k → MvPolynomial α ℝ) (data : Fin 7 → MvPolynomial α ℝ) :
    (univ : Set ℝ).Definable Language.ring {v : α → ℝ |
      IsGaussQuadraticComparator (fun i => MvPolynomial.eval v (F i)) (fun i => MvPolynomial.eval v (data i))} := by
  let x : Fin 3 → MvPolynomial (α ⊕ Fin 3) ℝ := fun i => MvPolynomial.X (Sum.inr i)
  let d (i : Fin 7) := MvPolynomial.rename (Sum.inl : α → α ⊕ Fin 3) (data i)
  let I := x 0 - d 0 * MvPolynomial.C (2⁻¹ : ℝ) * x 1^2 - d 1*x 1*x 2 -
    d 2 * MvPolynomial.C (2⁻¹ : ℝ) * x 2^2 - d 3*x 1 - d 4*x 2
  let F' := fun i => MvPolynomial.rename (Sum.inl : α → α ⊕ Fin 3) (F i)
  have h := realDefinable_forall (realPolynomial_eq_definable (phasePolynomialAt F' x)
    (phasePolynomialAt F' ![I,0,0] + d 5*x 1 + d 6*x 2))
  convert h using 1
  ext v
  have he (a : PhysicalSpace) : (fun i => MvPolynomial.eval (Sum.elim v a) (![I,0,0] i)) =
      (![gaussQuadraticInvariant (fun i => MvPolynomial.eval v (data i)) a,0,0] : PhysicalSpace) := by
    ext i
    fin_cases i
    · simp [I,x,d,gaussQuadraticInvariant,MvPolynomial.eval_rename,Function.comp_def,div_eq_mul_inv]
    · simp
    · simp
  simp only [mem_setOf_eq,IsGaussQuadraticComparator,phasePolynomialAt_eval,map_add,map_mul,he,
    polyProfile,x,d,F',MvPolynomial.eval_X,MvPolynomial.eval_rename,Function.comp_def,Sum.elim_inl,Sum.elim_inr]

abbrev GaussQuadraticWindowVariables (k : ℕ) := (GaussCutPhaseParam k ⊕ MonomialIndex k) ⊕ Fin 7

/-- Model selection remains a projection of all originally retained data. `W`
can impose the stopped degree, chosen normal root, coefficients, pivot and
compact normalization window. It is fixed jointly before the numerical stops. -/
def gaussQuadraticFamilyWithWindow (k : ℕ) (W : Set (GaussQuadraticWindowVariables k → ℝ)) : GaussRQModelFamily k :=
  {x | ∃ v : Fin 7 → ℝ, Sum.elim x v ∈ W ∧ IsGaussQuadraticComparator (x ∘ Sum.inr) v}

theorem gauss_quadratic_family_definable (k : ℕ) (W : Set (GaussQuadraticWindowVariables k → ℝ))
    (hW : (univ : Set ℝ).Definable Language.ring W) :
    (univ : Set ℝ).Definable Language.ring (gaussQuadraticFamilyWithWindow k W) := by
  have hF := isGaussQuadraticComparator_definable (k := k)
    (fun i => MvPolynomial.X (.inl (.inr i) : GaussQuadraticWindowVariables k))
    (fun i => MvPolynomial.X (.inr i))
  simpa only [gaussQuadraticFamilyWithWindow,mem_inter_iff,mem_setOf_eq,MvPolynomial.eval_X,
    Sum.elim_inl,Sum.elim_inr,Function.comp_def] using realDefinable_exists (hW.inter hF)

theorem gauss_quadratic_family_fiber (k : ℕ) (W : Set (GaussQuadraticWindowVariables k → ℝ))
    (p : GaussCutPhaseParam k → ℝ) (F : CoefficientSpace k) :
    F ∈ gaussModelsAt (gaussQuadraticFamilyWithWindow k W) p ↔
      ∃ v : Fin 7 → ℝ, Sum.elim (Sum.elim p F) v ∈ W ∧ IsGaussQuadraticComparator F v := Iff.rfl

end PaperI
