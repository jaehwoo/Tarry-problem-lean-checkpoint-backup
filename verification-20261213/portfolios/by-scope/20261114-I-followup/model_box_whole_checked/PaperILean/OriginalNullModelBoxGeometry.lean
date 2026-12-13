import PaperILean.OriginalGaussCoefficientPerturbation
import PaperILean.OriginalUpperIntegralBounds
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! The finite affine flow of the normalized exact null model at I887–895.
The formulas are polynomial over both the real and the complex field. -/

noncomputable section
namespace PaperI
open Matrix

def originalNullModelCenter {K : Type*} [Field K] (r B γ s t : K) : K :=
  r*s^2/2 + B*s*t + B*γ*t^3/6

def originalNullModelParameters {K : Type*} [Field K] (γ : K) (p : K × K) : K × K :=
  (p.1 + γ*p.2^2/2, p.2)

def originalNullModelInvariant {K : Type*} [Field K] (r B γ : K) (x : Fin 3 → K) : K :=
  x 0 - r*(x 1)^2/2 - B*x 1*x 2 + B*γ*(x 2)^3/3

def originalNullModelTangential {K : Type*} [Field K] (γ : K) (x : Fin 3 → K) : K :=
  x 1 - γ*(x 2)^2/2

def originalNullModelFlow {K : Type*} [Field K] (r B γ s t : K) : Fin 6 → K :=
  ![r*s+B*t, B*s+B*γ*t^2/2, originalNullModelCenter r B γ s t,
    γ*t, s+γ*t^2/2, t]

def originalNullModelAffineEval {K : Type*} [Field K] (g : Fin 6 → K) (x : Fin 3 → K) :
    Fin 3 → K :=
  ![x 0+g 0*x 1+g 1*x 2+g 2, x 1+g 3*x 2+g 4, x 2+g 5]

theorem originalNullModelInvariant_flow {K : Type*} [Field K] [CharZero K]
    (r B γ : K) (hrγ : r*γ = 0) (s t : K) (x : Fin 3 → K) :
    originalNullModelInvariant r B γ
      (originalNullModelAffineEval (originalNullModelFlow r B γ s t) x) =
      originalNullModelInvariant r B γ x := by
  rcases mul_eq_zero.mp hrγ with hr | hγ
  · subst r
    simp [originalNullModelInvariant, originalNullModelAffineEval, originalNullModelFlow,
      originalNullModelCenter]
    ring
  · subst γ
    simp [originalNullModelInvariant, originalNullModelAffineEval, originalNullModelFlow,
      originalNullModelCenter]
    ring

theorem originalNullModelTangential_flow {K : Type*} [Field K] [CharZero K]
    (r B γ s t : K) (x : Fin 3 → K) :
    originalNullModelTangential γ
      (originalNullModelAffineEval (originalNullModelFlow r B γ s t) x) =
      originalNullModelTangential γ x + s := by
  simp [originalNullModelTangential, originalNullModelAffineEval, originalNullModelFlow]
  ring

theorem originalNullModelFlow_comp (r B γ : ℝ) (hrγ : r*γ = 0) (s t u v : ℝ) :
    originalUpperAffineComp (originalNullModelFlow r B γ s t) (originalNullModelFlow r B γ u v) =
      originalNullModelFlow r B γ (s+u) (t+v) := by
  rcases mul_eq_zero.mp hrγ with hr | hγ
  · subst r
    funext i
    fin_cases i <;> simp [originalUpperAffineComp, originalNullModelFlow, originalNullModelCenter] <;> ring
  · subst γ
    funext i
    fin_cases i <;> simp [originalUpperAffineComp, originalNullModelFlow, originalNullModelCenter] <;> ring

@[simp] theorem originalNullModelFlow_zero (r B γ : ℝ) :
    originalNullModelFlow r B γ 0 0 = 0 := by
  funext i
  fin_cases i <;> simp [originalNullModelFlow, originalNullModelCenter]

theorem originalNullModelFlow_inv (r B γ : ℝ) (hrγ : r*γ = 0) (s t : ℝ) :
    originalUpperAffineInv (originalNullModelFlow r B γ s t) =
      originalNullModelFlow r B γ (-s) (-t) := by
  rcases mul_eq_zero.mp hrγ with hr | hγ
  · subst r
    funext i
    fin_cases i <;> simp [originalUpperAffineInv, originalNullModelFlow, originalNullModelCenter] <;> ring
  · subst γ
    funext i
    fin_cases i <;> simp [originalUpperAffineInv, originalNullModelFlow, originalNullModelCenter] <;> ring

theorem originalNullModelFlow_coefficients {k : ℕ} (F₀ : CoefficientSpace k)
    (f : ℝ → ℝ) (r B γ lam mu K : ℝ) (hrγ : r*γ = 0)
    (hF₀ : ∀ x, phase F₀ x = f (originalNullModelInvariant r B γ x) +
      lam*originalNullModelTangential γ x + mu*x 2 + K) (s t : ℝ) :
    originalUpperCoefficientPullback F₀ (originalNullModelFlow r B γ s t) = F₀ := by
  let g := originalNullModelFlow r B γ s t
  apply coefficient_ext
  intro x
  have h (w : PhysicalSpace) : phase F₀ (originalUpperAffineEval g w) = phase F₀ w + lam*s + mu*t := by
    have he : originalUpperAffineEval g w = originalNullModelAffineEval g w := rfl
    rw [he, hF₀, hF₀, originalNullModelInvariant_flow r B γ hrγ, originalNullModelTangential_flow]
    simp [g, originalNullModelAffineEval, originalNullModelFlow]
    ring
  have hz : (![g 2,g 4,g 5] : PhysicalSpace) = originalUpperAffineEval g 0 := by
    simp [originalUpperAffineEval]
  rw [originalUpperCoefficientPullback_phase, hz, h, h]
  simp [phase_zero]

def originalNullCoframe (γ t d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1,γ*t-d;0,1]

def originalNullCoframeInverse (γ t d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1,d-γ*t;0,1]

theorem originalNullCoframe_inverse (γ t d : ℝ) :
    originalNullCoframe γ t d * originalNullCoframeInverse γ t d = 1 ∧
    originalNullCoframeInverse γ t d * originalNullCoframe γ t d = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [originalNullCoframe, originalNullCoframeInverse, Matrix.mul_apply, Fin.sum_univ_two]

theorem originalNullCoframe_apply (γ t d ds dt : ℝ) :
    originalNullCoframe γ t d *ᵥ ![ds,dt] = ![ds+γ*t*dt-d*dt,dt] := by
  ext i
  fin_cases i <;> simp [originalNullCoframe, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

end PaperI
