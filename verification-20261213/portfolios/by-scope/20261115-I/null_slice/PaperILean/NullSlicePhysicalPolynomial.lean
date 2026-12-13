import PaperILean.OriginalGaussJointPolynomial
import PaperILean.OrderMSliceRows
import PaperILean.StrongAtlasRowElimination

/-! The divided difference and flat restriction of the original parent
normal polynomial. Both retain the true polynomial dependence on the phase. -/

noncomputable section
namespace PaperI.NullSlice

open MvPolynomial

private theorem exists_coordinateQuotient {σ : Type*} [DecidableEq σ]
    (P : MvPolynomial σ ℝ) (s : σ) :
    ∃ Q : MvPolynomial σ ℝ, (∀ x, eval x P = eval (Function.update x s 0) P + x s * eval x Q) ∧
      (∀ x, x s = 0 → eval x Q = eval x (pderiv s P)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    exact ⟨0,fun x => by simp,fun x hx => by simp⟩
  | add P R hP hR =>
    obtain ⟨Q,hQ,dQ⟩ := hP
    obtain ⟨S,hS,dS⟩ := hR
    refine ⟨Q+S,fun x => ?_,fun x hx => ?_⟩
    · simp only [map_add,hQ x,hS x]
      ring
    · simp [dQ x hx,dS x hx]
  | mul_X P j hP =>
    obtain ⟨Q,hQ,dQ⟩ := hP
    by_cases h : j = s
    · subst j
      exact ⟨P,fun x => by simp [mul_comm],fun x hx => by simp [pderiv_mul,hx]⟩
    · refine ⟨Q * X j,fun x => ?_,fun x hx => ?_⟩
      · rw [map_mul,eval_X,hQ x,map_mul,eval_X,Function.update_of_ne h,map_mul,eval_X]
        ring
      · simp [pderiv_mul,pderiv_X_of_ne h,dQ x hx,mul_comm]

def parentNormalJoint (k n : ℕ) : MvPolynomial (MonomialIndex k ⊕ Fin 3) ℝ :=
  originalPolynomialLinearFamily k (originalNormalLinear n)

theorem parentNormalJoint_eval {k : ℕ} (n : ℕ) (F : CoefficientSpace k) (x : PhysicalSpace) :
    eval (Sum.elim F x) (parentNormalJoint k n) = originalNormalPhase F n x := by
  rw [parentNormalJoint,originalPolynomialLinearFamily_eval,
    originalNormalLinear_apply,originalNormalPhase_eq_eval]
  rfl

def parentNormalQuotient (k n : ℕ) : MvPolynomial (MonomialIndex k ⊕ Fin 3) ℝ :=
  by classical exact (exists_coordinateQuotient (parentNormalJoint k n) (Sum.inr 0)).choose

private theorem set_normal_zero {k : ℕ} [DecidableEq (MonomialIndex k ⊕ Fin 3)] (F : CoefficientSpace k) (x y z : ℝ) :
    Function.update (Sum.elim F (![x,y,z] : PhysicalSpace)) (Sum.inr 0) 0 =
      Sum.elim F (![0,y,z] : PhysicalSpace) := by
  ext t
  cases t with
  | inl a => simp
  | inr j => fin_cases j <;> simp

theorem parentNormalQuotient_identity {k : ℕ} (n : ℕ) (F : CoefficientSpace k) (x y z : ℝ) :
    originalNormalPhase F n ![x,y,z] = originalNormalPhase F n ![0,y,z] +
      x * eval (Sum.elim F ![x,y,z]) (parentNormalQuotient k n) := by
  classical
  have h := (exists_coordinateQuotient (parentNormalJoint k n) (Sum.inr 0)).choose_spec.1
    (Sum.elim F (![x,y,z] : PhysicalSpace))
  rw [set_normal_zero,parentNormalJoint_eval,parentNormalJoint_eval] at h
  exact h

private theorem parentNormalJoint_pderiv (k n : ℕ) :
    pderiv (Sum.inr (0 : Fin 3)) (parentNormalJoint k n) = parentNormalJoint k (n+1) := by
  classical
  simp only [parentNormalJoint,originalPolynomialLinearFamily,map_sum,pderiv_mul,
    pderiv_X_of_ne (Sum.inl_ne_inr : Sum.inl _ ≠ Sum.inr _),zero_mul,zero_add,
    pderiv_rename Sum.inr_injective,originalNormalLinear,LinearMap.comp_apply,
    Derivation.coeFn_coe]

theorem parentNormalQuotient_at_zero {k : ℕ} (n : ℕ) (F : CoefficientSpace k) :
    eval (Sum.elim F (0 : PhysicalSpace)) (parentNormalQuotient k n) =
      originalNormalPhase F (n+1) 0 := by
  classical
  have h := (exists_coordinateQuotient (parentNormalJoint k n) (Sum.inr 0)).choose_spec.2
    (Sum.elim F (0 : PhysicalSpace)) rfl
  exact h.trans (by rw [parentNormalJoint_pderiv,parentNormalJoint_eval])

open StrongAtlasFixedInjectivity StrongAtlasActualConstantColumn

private def flatNormalHom : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] BiPoly :=
  aeval ![0,X 0,X 1]

def flatParentNormal {k : ℕ} (n : ℕ) (F : CoefficientSpace k) : BiPoly :=
  flatNormalHom (originalNormalPolynomial F n)

theorem flatParentNormal_eval {k : ℕ} (n : ℕ) (F : CoefficientSpace k)
    (v : Tangent) : eval v (flatParentNormal n F) = originalNormalPhase F n ![0,v 0,v 1] := by
  rw [flatParentNormal,flatNormalHom,MvPolynomial.map_aeval,originalNormalPhase_eq_eval]
  have h : (eval v).comp (algebraMap ℝ BiPoly) = RingHom.id ℝ := by
    ext a
    exact eval_C a
  rw [h]
  have hargs : (fun i : Fin 3 => eval v ((![0,X 0,X 1] : Fin 3 → BiPoly) i)) =
      (![0,v 0,v 1] : PhysicalSpace) := by
    funext i
    fin_cases i <;> simp
  rw [hargs]
  rfl

private theorem flatNormalHom_monomial (e : Fin 3 →₀ ℕ) (a : ℝ) :
    flatNormalHom (monomial e a) =
      if e 0 = 0 then monomial (rowExponent (e 1) (e 2)) a else 0 := by
  rw [flatNormalHom,aeval_monomial,Finsupp.prod_fintype _ _ (by intro; simp)]
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,mul_one]
  classical
  by_cases h : e 0 = 0
  · rw [if_pos h,h,pow_zero,one_mul,X_pow_eq_monomial,X_pow_eq_monomial,monomial_mul,mul_one,
      algebraMap_eq,C_mul_monomial,mul_one]
    congr 1
  · rw [if_neg h,zero_pow h,zero_mul,mul_zero]

theorem flatNormalHom_coeff (P : MvPolynomial (Fin 3) ℝ) (i j : ℕ) :
    coeff (rowExponent i j) (flatNormalHom P) =
      coeff (Finsupp.single 2 j + Finsupp.single 1 i) P := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => rw [map_add,coeff_add,coeff_add,hP,hQ]
  | monomial e a =>
    rw [flatNormalHom_monomial,coeff_monomial]
    have hx : (Finsupp.single 2 j + Finsupp.single 1 i : Fin 3 →₀ ℕ) 0 = 0 := by simp
    by_cases he : e 0 = 0
    · rw [if_pos he,coeff_monomial]
      have iff_eq : rowExponent (e 1) (e 2) = rowExponent i j ↔
          e = Finsupp.single 2 j + Finsupp.single 1 i := by
        constructor
        · intro h
          have h1 := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
          have h2 := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
          simp only [(StrongAtlas.rowExponent_coordinates _ _).1] at h1
          simp only [(StrongAtlas.rowExponent_coordinates _ _).2] at h2
          ext l
          fin_cases l <;> simp [he,h1,h2]
        · intro h
          rw [h]
          simp
      simp only [iff_eq]
    · rw [if_neg he,coeff_zero,if_neg]
      intro h
      exact he ((congrArg (fun d : Fin 3 →₀ ℕ => d 0) h).trans hx)

private theorem iterated_x_eq_repeated (n : ℕ) (P : MvPolynomial (Fin 3) ℝ) :
    iteratedPolynomialPartial n (fun _ => 0) P = repeatedPolynomialPartial 0 n P := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih =>
      change pderiv 0 (iteratedPolynomialPartial n (fun _ => 0) P) = _
      rw [ih,polynomialPartial_repeated]
      rfl

theorem flatParentNormal_null_coeff {k m : ℕ} (hm : 2 ≤ m) (hk : m + 1 ≤ k)
    (F : CoefficientSpace k) (i : Fin 4) :
    coeff (rowExponent (OrderMSlice.Chart.null.yOrders i) (OrderMSlice.Chart.null.zOrders i))
      (flatParentNormal (m-1) F) = ((m-1).factorial : ℝ) * F (OrderMSlice.rowIndex .null hm hk i) := by
  rw [flatParentNormal,flatNormalHom_coeff,originalNormalPolynomial,iterated_x_eq_repeated,
    coeff_repeatedPolynomialPartial,← coefficientPolynomial_coeff F,
    OrderMSlice.monomialExponent_rowIndex]
  simp [OrderMSlice.rowExponent,Nat.one_ascFactorial]

end PaperI.NullSlice
