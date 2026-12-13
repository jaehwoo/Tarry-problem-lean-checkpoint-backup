import RegularCorrectionDerivative
import PaperILean.RealPolynomialDefinability

open FirstOrder Set
open scoped BigOperators Matrix
noncomputable section
namespace PaperI.RegularJointOrbit
open RegularSectionDifferential RegularCorrectionDerivative OriginalHaarOrbitPolynomial
open MvPolynomial
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing
open Classical

abbrev Variables (k : ℕ) := AugmentedCoordinateIndex k ⊕ Fin 6
abbrev JointPoly (k : ℕ) := MvPolynomial (Variables k) ℝ

private def stateVar {k : ℕ} (i : AugmentedCoordinateIndex k) : JointPoly k := X (Sum.inl i)
private def groupVar {k : ℕ} (i : Fin 6) : JointPoly k := X (Sum.inr i)

/-- The original matrix with its six ordinary group variables. -/
private def upperPoly (k : ℕ) : Matrix (Fin 3) (Fin 3) (JointPoly k) :=
  !![1, groupVar 0, groupVar 1; 0, 1, groupVar 3; 0, 0, 1]

private def translatePoly (k : ℕ) : Fin 3 → JointPoly k := ![groupVar 2, groupVar 4, groupVar 5]

/-- One joint polynomial for each actual output coordinate, with all coefficients of both the
quotient polynomial and the physical affine state retained as variables. -/
def jointOutputPoly {k : ℕ} : AugmentedCoordinateIndex k → JointPoly k
  | .inl α => ∑ β : MonomialIndex k, stateVar (.inl β) *
      rename Sum.inr (orbitPolynomial (Pi.single β 1) α)
  | .inr (.inl i) => stateVar (.inr (.inl i)) +
      ∑ l, stateVar (.inr (.inr (i,l))) * translatePoly k l
  | .inr (.inr (i,j)) => ∑ l, stateVar (.inr (.inr (i,l))) * upperPoly k l j

private theorem eval_upperPoly {k : ℕ} (w : AugmentedCoordinateIndex k → ℝ)
    (g : Fin 6 → ℝ) (i j : Fin 3) :
    eval (Sum.elim w g) (upperPoly k i j) = originalUpperLinearMatrix g i j := by
  fin_cases i <;> fin_cases j <;> simp [upperPoly, originalUpperLinearMatrix, groupVar]

private theorem eval_translatePoly {k : ℕ} (w : AugmentedCoordinateIndex k → ℝ)
    (g : Fin 6 → ℝ) (i : Fin 3) :
    eval (Sum.elim w g) (translatePoly k i) = (![g 2,g 4,g 5] : PhysicalSpace) i := by
  fin_cases i <;> simp [translatePoly, groupVar]

theorem eval_jointOutputPoly {k : ℕ} (w : AugmentedCoordinateIndex k → ℝ)
    (g : Fin 6 → ℝ) (j : AugmentedCoordinateIndex k) :
    eval (Sum.elim w g) (jointOutputPoly j) =
      augmentedStateCoordinates k (augmentedPullback ((augmentedStateCoordinates k).symm w) g) j := by
  classical
  rcases j with α | (i | ⟨i,j⟩)
  · let F : CoefficientSpace k := fun β => w (.inl β)
    let L := affineCoefficientMap k ![g 2,g 4,g 5] (originalUpperLinearMatrix g)
    have hex : ∑ β : MonomialIndex k, F β • (Pi.single β (1 : ℝ) : CoefficientSpace k) = F := by
      ext β
      simp [Pi.single_apply, Pi.smul_apply]
    have he := congrArg (fun f : CoefficientSpace k => L f α) hex
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at he
    simp only [jointOutputPoly, MvPolynomial.eval_sum, map_mul, stateVar, eval_X,
      eval_rename, Sum.elim_inl, Function.comp_def, Sum.elim_inr, orbitPolynomial_eval]
    exact he
  · simp only [jointOutputPoly, map_add, MvPolynomial.eval_sum, map_mul, stateVar,
      eval_X, Sum.elim_inl, eval_translatePoly]
    rfl
  · simp only [jointOutputPoly, MvPolynomial.eval_sum, map_mul, stateVar, eval_X,
      Sum.elim_inl, eval_upperPoly]
    rfl

/-- The joint five-output fiber for a fixed grid target has a real-ring formula in the entire
augmented state and the original six group coordinates. -/
theorem definable_actual_level {k : ℕ} (rows : Fin 5 → AugmentedCoordinateIndex k) (q : Fin 5 → ℝ) :
    (univ : Set ℝ).Definable Language.ring {v : Variables k → ℝ |
      orbitOutputMap ((augmentedStateCoordinates k).symm (v ∘ Sum.inl)) rows (v ∘ Sum.inr) = q} := by
  let Q (i : Fin 5) := jointOutputPoly (rows i) - MvPolynomial.C (q i)
  have h := Set.definable_finset_biInter (fun i => realPolynomial_zero_definable (Q i)) Finset.univ
  convert h using 1
  ext v
  have hpack : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by funext j; cases j <;> rfl
  simp only [mem_setOf_eq, mem_iInter, Finset.mem_univ, forall_const, Q, map_sub, eval_C,
    sub_eq_zero, funext_iff]
  constructor <;> intro hv i
  · rw [← hpack,eval_jointOutputPoly]
    exact hv i
  · have hi := hv i
    rwa [← hpack,eval_jointOutputPoly] at hi

private theorem along_line {k : ℕ} (P : JointPoly k) (w : AugmentedCoordinateIndex k → ℝ)
    (g u : Fin 6 → ℝ) :
    HasDerivAt (fun t : ℝ => eval (Sum.elim w (g + t • u)) P)
      (∑ i : Fin 6, eval (Sum.elim w g) (pderiv (.inr i) P) * u i) 0 := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (0 : ℝ) a
  | add P Q hP hQ =>
    simpa only [map_add, add_mul, Finset.sum_add_distrib] using hP.add hQ
  | mul_X P j hP =>
    have hx : HasDerivAt (fun t : ℝ => (Sum.elim w (g + t • u)) j)
        (Sum.elim (fun _ => 0) u j) 0 := by
      rcases j with j | j
      · exact hasDerivAt_const _ _
      · simpa using (hasDerivAt_const (0 : ℝ) (g j)).add ((hasDerivAt_id (0 : ℝ)).mul_const (u j))
    have hh := hP.mul hx
    convert hh using 1
    · ext t
      simp
    · simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, eval_X, add_mul,
        Finset.sum_add_distrib, zero_smul, add_zero]
      cases j with
      | inl j =>
        simp [pderiv_X, mul_comm, mul_left_comm, mul_assoc, Finset.sum_mul, Finset.mul_sum]
      | inr j =>
        have delta (i : Fin 6) : pderiv (Sum.inr i) (X (Sum.inr j) : JointPoly k) = if i = j then 1 else 0 := by
          by_cases h : i = j
          · simp [h]
          · simp [pderiv_X_of_ne (show (Sum.inr i : Variables k) ≠ Sum.inr j by simpa using h), h]
        simp only [delta, apply_ite (eval _), map_one, map_zero, mul_ite, ite_mul, mul_one,
          mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Sum.elim_inr]
        simp only [mul_assoc, ← Finset.mul_sum]
        ring

def jointJacobian {k : ℕ} (r : AugmentedCoordinateIndex k) (i : Fin 6) : JointPoly k :=
  pderiv (.inr i) (jointOutputPoly r)

theorem eval_jointJacobian {k : ℕ} (w : AugmentedCoordinateIndex k → ℝ)
    (g : Fin 6 → ℝ) (rows : Fin 5 → AugmentedCoordinateIndex k) (u : Fin 6 → ℝ) (r : Fin 5) :
    fderiv ℝ (orbitOutputMap ((augmentedStateCoordinates k).symm w) rows) g u r =
      ∑ i, eval (Sum.elim w g) (jointJacobian (rows r) i) * u i := by
  let F := orbitOutputMap ((augmentedStateCoordinates k).symm w) rows
  have hp : HasDerivAt (fun t : ℝ => g + t • u) u 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) g).add ((hasDerivAt_id (0 : ℝ)).smul_const u)
  have hd : HasFDerivAt F (fderiv ℝ F g) (g + (0:ℝ) • u) := by
    simpa using ((contDiff_orbitOutputMap _ rows).differentiable (by simp) g).hasFDerivAt
  have h := (hasDerivAt_pi.mp (hd.comp_hasDerivAt 0 hp)) r
  apply h.unique
  simpa only [eval_jointOutputPoly] using along_line (jointOutputPoly (rows r)) w g u

#print axioms eval_jointJacobian

#print axioms eval_jointOutputPoly
#print axioms definable_actual_level
end PaperI.RegularJointOrbit
