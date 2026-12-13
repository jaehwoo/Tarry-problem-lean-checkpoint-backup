import PaperILean.NullSliceShearRows
import PaperILean.StrongAtlasJetAlgebra

/-! The triangular inverse row operation reads the actual graph Taylor
coefficients under a fixed centered shear, using only the retained rows. -/

noncomputable section
namespace PaperI.NullSlice

open MvPolynomial Matrix StrongAtlas
open StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity

def shearCoordinates (P : SeedPolynomial) (v : Tangent) : Tangent :=
  ![v 0 + eval v (liftVertical P), v 1]

theorem shearCoordinates_eval (P : SeedPolynomial) (Q : GraphPolynomial) (v : Tangent) :
    eval v (shearGraph P Q) = eval (shearCoordinates P v) Q := by
  have h : (eval v).comp (algebraMap ℝ GraphPolynomial) = RingHom.id ℝ := by
    ext a
    exact eval_C a
  rw [shearGraph,MvPolynomial.map_aeval,h]
  have he : (fun i : Fin 2 => eval v ((![X 0+liftVertical P,X 1] : Fin 2 → GraphPolynomial) i)) =
      shearCoordinates P v := by
    funext i
    fin_cases i <;> simp [shearCoordinates]
  rw [he]
  rfl

theorem shearCoordinates_inverse (P : SeedPolynomial) (v : Tangent) :
    shearCoordinates P (shearCoordinates (-P) v) = v := by
  ext i
  fin_cases i
  · have h : eval (shearCoordinates (-P) v) (liftVertical P) = eval v (liftVertical P) := by
      rw [← shearCoordinates_eval,shearGraph_liftVertical]
    change v 0 + eval v (liftVertical (-P)) +
      eval (shearCoordinates (-P) v) (liftVertical P) = v 0
    rw [h]
    simp [liftVertical]
  · rfl

theorem shearCoordinates_center (P : SeedPolynomial) (hP : coeff 0 P = 0) :
    shearCoordinates P 0 = 0 := by
  have h : eval (0 : Tangent) (liftVertical P) = 0 := by
    rw [show eval (0 : Tangent) (liftVertical P) = constantCoeff (liftVertical P) from
        DFunLike.congr_fun MvPolynomial.eval_zero _,liftVertical,constantCoeff_rename,
        constantCoeff_eq,hP]
  funext i
  fin_cases i
  · change (0 : ℝ) + eval (0 : Tangent) (liftVertical P) = 0
    rw [h,add_zero]
  · rfl

theorem shearCoordinates_contDiff (P : SeedPolynomial) (n : WithTop ℕ∞) :
    ContDiff ℝ n (shearCoordinates P) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ n (fun v : Tangent => v 0 + eval v (liftVertical P))
    exact (contDiff_apply ℝ ℝ (0 : Fin 2)).add
      (BinaryExternalJetTransport.contDiff_evalPolynomial (liftVertical P) n)
  · exact contDiff_apply ℝ ℝ (1 : Fin 2)

theorem shearGraph_restored_jet (P : SeedPolynomial) (hP : coeff 0 P = 0)
    (f : Tangent → ℝ) (N i j : ℕ) (hf : ContDiffAt ℝ (N : WithTop ℕ∞) f 0)
    (hij : i+j ≤ N) :
    coeff (rowExponent i j)
        (shearGraph (-P) (tangentTaylorPolynomial N (f ∘ shearCoordinates P))) =
      spatialTaylorCoeff i j f := by
  let Q := tangentTaylorPolynomial N (f ∘ shearCoordinates P)
  let p := shearCoordinates (-P)
  let h := f ∘ shearCoordinates P
  have hp : ContDiffAt ℝ (N : WithTop ℕ∞) p 0 := (shearCoordinates_contDiff (-P) N).contDiffAt
  have hp0 : p 0 = 0 := shearCoordinates_center (-P) (by simp [hP])
  have he : (fun v => eval v (shearGraph (-P) Q)) = (fun v => eval v Q) ∘ p := by
    funext v
    exact shearCoordinates_eval (-P) Q v
  have hc : h ∘ p = f := by
    funext v
    exact congrArg f (shearCoordinates_inverse P v)
  have hh : ContDiffAt ℝ (N : WithTop ℕ∞) h 0 := by
    have hf' : ContDiffAt ℝ (N : WithTop ℕ∞) f (shearCoordinates P 0) := by
      rwa [shearCoordinates_center P hP]
    exact hf'.comp 0 (shearCoordinates_contDiff P N).contDiffAt
  have hle : ((i+j : ℕ) : WithTop ℕ∞) ≤ N := by exact_mod_cast hij
  have hQ : ContDiffAt ℝ (i+j : ℕ) (fun v => eval v Q) (p 0) :=
    (BinaryExternalJetTransport.contDiff_evalPolynomial Q (i+j : ℕ)).contDiffAt
  have hh' : ContDiffAt ℝ (i+j : ℕ) h (p 0) := hp0.symm ▸ hh.of_le hle
  have hDeriv (s : ℕ) (hs : s ≤ i+j) :
      (ftaylorSeries ℝ (fun v => eval v Q) (p 0)) s = (ftaylorSeries ℝ h (p 0)) s := by
    rw [hp0]
    exact tangentTaylorPolynomial_derivative N h hh s (hs.trans hij)
  rw [← spatialTaylorCoeff_eval,he,← hc,spatialTaylorCoeff,spatialTaylorCoeff,
    BinaryExternalJetTransport.iteratedFDeriv_comp_of_contDiffAt 0 hQ (hp.of_le hle),
    BinaryExternalJetTransport.iteratedFDeriv_comp_of_contDiffAt 0 hh' (hp.of_le hle),
    BinaryExternalJetTransport.taylorComp_congr_to_order (i+j) _ _ _ _ hDeriv (fun _ _ => rfl)]

end PaperI.NullSlice
