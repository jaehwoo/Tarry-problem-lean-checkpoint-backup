import PaperILean.OriginalFullParentCoreCoefficient
import PaperILean.OriginalFullParentCoreRootJets
import Mathlib.Algebra.MvPolynomial.Monad

/-! First-order equations for conditioned null reference models and the
original selected normal and null equations in an actual moving frame. -/

noncomputable section
namespace PaperI.FullParentCore
open Set FirstOrder
open scoped BigOperators Classical
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

theorem eval_polynomial_substitution {α β : Type*} (P : β → MvPolynomial α ℝ)
    (Q : MvPolynomial β ℝ) (a : α → ℝ) :
    MvPolynomial.eval a (MvPolynomial.bind₁ P Q) = MvPolynomial.eval (fun i => MvPolynomial.eval a (P i)) Q := by
  rw [MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁]
  rfl

def phasePolynomialAt {α : Type*} {k : ℕ} (F : MonomialIndex k → MvPolynomial α ℝ)
    (x : Fin 3 → MvPolynomial α ℝ) : MvPolynomial α ℝ :=
  ∑ i : MonomialIndex k, F i * ∏ j : Fin 3, x j ^ (i.val j).val

theorem phasePolynomialAt_eval {α : Type*} {k : ℕ} (F : MonomialIndex k → MvPolynomial α ℝ)
    (x : Fin 3 → MvPolynomial α ℝ) (v : α → ℝ) :
    MvPolynomial.eval v (phasePolynomialAt F x) = phase (fun i => MvPolynomial.eval v (F i))
      (fun i => MvPolynomial.eval v (x i)) := by
  simp [phasePolynomialAt,phase]

def polyProfile {k : ℕ} (F : CoefficientSpace k) (x : ℝ) : ℝ := phase F ![x,0,0]

def isOriginalProfileModel {k : ℕ} (F : CoefficientSpace k) (r B γ lam mu : ℝ) : Prop :=
  ∀ x : PhysicalSpace, phase F x = polyProfile F (originalNullModelInvariant r B γ x) +
    lam*originalNullModelTangential γ x + mu*x 2

theorem isOriginalProfileModel_iff {k : ℕ} (F : CoefficientSpace k) (r B γ lam mu : ℝ) :
    isOriginalProfileModel F r B γ lam mu ↔ ∃ (f : ℝ → ℝ) (K : ℝ), ∀ x : PhysicalSpace,
      phase F x = f (originalNullModelInvariant r B γ x) + lam*originalNullModelTangential γ x + mu*x 2 + K := by
  constructor
  · intro h
    exact ⟨polyProfile F,0,fun x => by simpa using h x⟩
  · rintro ⟨f,K,h⟩ x
    have hp (t : ℝ) : polyProfile F t = f t+K := by
      simpa [polyProfile,originalNullModelInvariant,originalNullModelTangential] using h (![t,0,0] : PhysicalSpace)
    rw [hp,h]
    ring

theorem isOriginalProfileModel_definable {α : Type*} [Finite α] {k : ℕ}
    (F : MonomialIndex k → MvPolynomial α ℝ) (r B γ lam mu : MvPolynomial α ℝ) :
    (univ : Set ℝ).Definable Language.ring {v : α → ℝ |
      isOriginalProfileModel (fun i => MvPolynomial.eval v (F i)) (MvPolynomial.eval v r)
        (MvPolynomial.eval v B) (MvPolynomial.eval v γ) (MvPolynomial.eval v lam) (MvPolynomial.eval v mu)} := by
  let x : Fin 3 → MvPolynomial (α ⊕ Fin 3) ℝ := fun i => MvPolynomial.X (Sum.inr i)
  let R := MvPolynomial.rename (Sum.inl : α → α ⊕ Fin 3) r
  let D := MvPolynomial.rename (Sum.inl : α → α ⊕ Fin 3) B
  let G := MvPolynomial.rename (Sum.inl : α → α ⊕ Fin 3) γ
  let L := MvPolynomial.rename (Sum.inl : α → α ⊕ Fin 3) lam
  let U := MvPolynomial.rename (Sum.inl : α → α ⊕ Fin 3) mu
  let I := x 0 - MvPolynomial.C (2⁻¹ : ℝ)*R*x 1^2 - D*x 1*x 2 + MvPolynomial.C (3⁻¹ : ℝ)*D*G*x 2^3
  let T := x 1 - MvPolynomial.C (2⁻¹ : ℝ)*G*x 2^2
  let F' := fun i => MvPolynomial.rename (Sum.inl : α → α ⊕ Fin 3) (F i)
  have h := realDefinable_forall (realPolynomial_eq_definable (phasePolynomialAt F' x)
    (phasePolynomialAt F' ![I,0,0] + L*T + U*x 2))
  convert h using 1
  ext v
  simp only [Set.mem_setOf_eq,isOriginalProfileModel,phasePolynomialAt_eval,map_add,map_mul,map_pow,map_sub,
    polyProfile, I, T, x, R, D, G, L, U, F', MvPolynomial.eval_C,MvPolynomial.eval_X,
    MvPolynomial.eval_rename, Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  have he (a : PhysicalSpace) : (fun i => (MvPolynomial.eval (Sum.elim v a)) (![I,0,0] i)) =
      (![originalNullModelInvariant (MvPolynomial.eval v r) (MvPolynomial.eval v B) (MvPolynomial.eval v γ) a,0,0]
        : PhysicalSpace) := by
    ext j
    fin_cases j
    · simp [I,x,R,D,G,MvPolynomial.eval_rename,Function.comp_def,originalNullModelInvariant]
      ring
    · simp
    · simp
  have ht (a : PhysicalSpace) : a 1 - (2 : ℝ)⁻¹ * MvPolynomial.eval v γ * a 2^2 =
      originalNullModelTangential (MvPolynomial.eval v γ) a := by
    unfold originalNullModelTangential
    ring
  constructor <;> intro hv a <;> specialize hv a
  · rw [he]
    rwa [ht]
  · rw [he] at hv
    rwa [ht] at hv

def normalJetPolynomialAt {α : Type*} {k : ℕ} (F : MonomialIndex k → MvPolynomial α ℝ)
    (x : Fin 3 → MvPolynomial α ℝ) (L : MvPolynomial (Fin 3) ℝ →ₗ[ℝ] MvPolynomial (Fin 3) ℝ) :
    MvPolynomial α ℝ :=
  MvPolynomial.bind₁ (Sum.elim F x) (originalPolynomialLinearFamily k L)

theorem normalJetPolynomialAt_eval {α : Type*} {k : ℕ} (F : MonomialIndex k → MvPolynomial α ℝ)
    (x : Fin 3 → MvPolynomial α ℝ) (L : MvPolynomial (Fin 3) ℝ →ₗ[ℝ] MvPolynomial (Fin 3) ℝ)
    (v : α → ℝ) : MvPolynomial.eval v (normalJetPolynomialAt F x L) =
      MvPolynomial.eval (fun j => MvPolynomial.eval v (x j))
        (L (coefficientPolynomial (fun i => MvPolynomial.eval v (F i)))) := by
  have he : (fun i => MvPolynomial.eval v (Sum.elim F x i)) =
      Sum.elim (fun i => MvPolynomial.eval v (F i)) (fun j => MvPolynomial.eval v (x j)) := by
    funext i; cases i <;> rfl
  rw [normalJetPolynomialAt,eval_polynomial_substitution,he,originalPolynomialLinearFamily_eval]

def originalNormalValuePolynomial {α : Type*} {k : ℕ} (F : MonomialIndex k → MvPolynomial α ℝ)
    (x : Fin 3 → MvPolynomial α ℝ) (n : ℕ) : MvPolynomial α ℝ :=
  normalJetPolynomialAt F x (originalNormalLinear n)

theorem originalNormalValuePolynomial_eval {α : Type*} {k : ℕ} (F : MonomialIndex k → MvPolynomial α ℝ)
    (x : Fin 3 → MvPolynomial α ℝ) (n : ℕ) (v : α → ℝ) :
    MvPolynomial.eval v (originalNormalValuePolynomial F x n) =
      originalNormalPhase (fun i => MvPolynomial.eval v (F i)) n (fun j => MvPolynomial.eval v (x j)) := by
  rw [originalNormalValuePolynomial,normalJetPolynomialAt_eval,originalNormalLinear_apply,originalNormalPhase_eq_eval]
  rfl

def originalNormalFirstPolynomial {α : Type*} {k : ℕ} (F : MonomialIndex k → MvPolynomial α ℝ)
    (x u : Fin 3 → MvPolynomial α ℝ) (n : ℕ) : MvPolynomial α ℝ :=
  ∑ i : Fin 3, u i * normalJetPolynomialAt F x ((MvPolynomial.pderiv i).toLinearMap.comp (originalNormalLinear n))

theorem originalNormalFirstPolynomial_eval {α : Type*} {k : ℕ} (F : MonomialIndex k → MvPolynomial α ℝ)
    (x u : Fin 3 → MvPolynomial α ℝ) (n : ℕ) (v : α → ℝ) :
    MvPolynomial.eval v (originalNormalFirstPolynomial F x u n) =
      normalFirstForm (fun i => MvPolynomial.eval v (F i)) n (fun j => MvPolynomial.eval v (x j))
        (fun j => MvPolynomial.eval v (u j)) := by
  simp only [originalNormalFirstPolynomial,normalFirstForm,MvPolynomial.eval_sum,map_mul,
    normalJetPolynomialAt_eval,LinearMap.comp_apply,originalNormalLinear_apply]
  rfl

def originalNormalSecondPolynomial {α : Type*} {k : ℕ} (F : MonomialIndex k → MvPolynomial α ℝ)
    (x u w : Fin 3 → MvPolynomial α ℝ) (n : ℕ) : MvPolynomial α ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, u i * w j * normalJetPolynomialAt F x
    ((MvPolynomial.pderiv i).toLinearMap.comp ((MvPolynomial.pderiv j).toLinearMap.comp (originalNormalLinear n)))

theorem originalNormalSecondPolynomial_eval {α : Type*} {k : ℕ} (F : MonomialIndex k → MvPolynomial α ℝ)
    (x u w : Fin 3 → MvPolynomial α ℝ) (n : ℕ) (v : α → ℝ) :
    MvPolynomial.eval v (originalNormalSecondPolynomial F x u w n) =
      normalSecondForm (fun i => MvPolynomial.eval v (F i)) n (fun j => MvPolynomial.eval v (x j))
        (fun j => MvPolynomial.eval v (u j)) (fun j => MvPolynomial.eval v (w j)) := by
  simp only [originalNormalSecondPolynomial,normalSecondForm,MvPolynomial.eval_sum,map_mul,
    normalJetPolynomialAt_eval,LinearMap.comp_apply,originalNormalLinear_apply]
  rfl

theorem originalNullFrameRows_definable {α : Type*} {k : ℕ} (F : MonomialIndex k → MvPolynomial α ℝ)
    (g : Fin 6 → MvPolynomial α ℝ) (n : ℕ) :
    (univ : Set ℝ).Definable Language.ring {v : α → ℝ |
      originalNullFrameRows (fun i => MvPolynomial.eval v (F i)) n (fun i => MvPolynomial.eval v (g i))} := by
  let x : Fin 3 → MvPolynomial α ℝ := ![g 2,g 4,g 5]
  let y : Fin 3 → MvPolynomial α ℝ := ![g 0,1,0]
  let z : Fin 3 → MvPolynomial α ℝ := ![g 1,g 3,1]
  have h := (realPolynomial_zero_definable (originalNormalValuePolynomial F x n)).inter
    ((realPolynomial_zero_definable (originalNormalFirstPolynomial F x y n)).inter
      ((realPolynomial_zero_definable (originalNormalFirstPolynomial F x z n)).inter
        (realPolynomial_zero_definable (originalNormalSecondPolynomial F x z z n))))
  convert h using 1
  ext v
  have hx : (fun i => MvPolynomial.eval v (x i)) = frameCenter (fun i => MvPolynomial.eval v (g i)) := by
    ext i; fin_cases i <;> simp [x,frameCenter]
  have hy : (fun i => MvPolynomial.eval v (y i)) = frameY (fun i => MvPolynomial.eval v (g i)) := by
    ext i; fin_cases i <;> simp [y,frameY]
  have hz : (fun i => MvPolynomial.eval v (z i)) = frameZ (fun i => MvPolynomial.eval v (g i)) := by
    ext i; fin_cases i <;> simp [z,frameZ]
  simp only [Set.mem_setOf_eq,mem_inter_iff,originalNormalValuePolynomial_eval,
    originalNormalFirstPolynomial_eval,originalNormalSecondPolynomial_eval,hx,hy,hz,originalNullFrameRows]

end PaperI.FullParentCore
