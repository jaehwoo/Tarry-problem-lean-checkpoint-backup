import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Paper I, the exact grade removal used in regular cases 10 and 11.
The formal variable in the homogenized coefficient records total x,y degree. -/

namespace PaperI.RegularActualMixed
noncomputable section

open Polynomial
open scoped Polynomial BigOperators

def affineLinear {R : Type*} [CommRing R] [Nontrivial R] (u v : R) : R[X] :=
  C u * X + C v

private theorem affineDegree {R : Type*} [CommRing R] [Nontrivial R] (u v : R) :
    (affineLinear u v).natDegree ≤ 1 := by
  apply (natDegree_add_le _ _).trans
  apply max_le
  · exact natDegree_mul_le.trans (by simp)
  · simp

private theorem affineTop {R : Type*} [CommRing R] [Nontrivial R] (u v : R) :
    (affineLinear u v).coeff 1 = u := by simp [affineLinear, coeff_C_mul]

/-- Original upper-affine substitution applied to a monomial after scaling the
two graded variables. Choose R to be the polynomial ring in x,y,z to obtain
the physical multivariate identity over the reals. -/
def scaledMonomial {R : Type*} [CommRing R] [Nontrivial R] (a b c d e f x y z : R) (i j l : ℕ) : R[X] :=
  affineLinear (x+a*y) (b*z+c) ^ i * affineLinear y (d*z+e) ^ j * C ((z+f)^l)

theorem exactGrade {R : Type*} [CommRing R] [Nontrivial R] (a b c d e f x y z : R) (i j l : ℕ) :
    let F := scaledMonomial a b c d e f x y z i j l
    F.natDegree ≤ i+j ∧ F.coeff (i+j) = (x+a*y)^i * y^j * (z+f)^l := by
  have deg (u v : R) (n : ℕ) : (affineLinear u v ^ n).natDegree ≤ n := by
    exact natDegree_pow_le.trans ((Nat.mul_le_mul_left n (affineDegree u v)).trans_eq (Nat.mul_one n))
  have top (u v : R) (n : ℕ) : (affineLinear u v ^ n).coeff n = u^n := by
    simpa only [Nat.mul_one, affineTop] using
      (coeff_pow_of_natDegree_le (m:=n) (affineDegree u v))
  let P := affineLinear (x+a*y) (b*z+c)^i
  let Q := affineLinear y (d*z+e)^j
  have hd : (P*Q).natDegree ≤ i+j :=
    natDegree_mul_le.trans (Nat.add_le_add (deg ..) (deg ..))
  have hC : (C ((z+f)^l)).natDegree ≤ 0 := by simp only [natDegree_C, le_refl]
  dsimp only
  constructor
  · exact natDegree_mul_le.trans ((Nat.add_le_add hd hC).trans_eq (Nat.add_zero _))
  · change (P*Q*C ((z+f)^l)).coeff (i+j) = _
    rw [show i+j=i+j+0 by simp, coeff_mul_of_natDegree_le hd hC,
      coeff_mul_of_natDegree_le (deg ..) (deg ..), coeff_C_zero]
    simp only [P,Q,top]

/-- The original selected rows and columns have been ordered with equal x,y
grades by matching their multiplicities. The additive maps may in particular
extract a specified monomial coefficient in the other three variables. -/
theorem actual_selected_minor {R S n : Type*} [CommRing R] [Nontrivial R]
    [CommRing S] [Fintype n] [DecidableEq n]
    (i j l : n → ℕ) (a b c d e f : n → R) (x y z : R) (row : n → R →+ S) :
    let A : Matrix n n S := fun r v =>
      row r ((scaledMonomial (a r) (b r) (c r) (d r) (e r) (f r) x y z
        (i v) (j v) (l v)).coeff (i r + j r))
    let B : Matrix n n S := fun r v =>
      row r ((scaledMonomial (a r) 0 0 0 0 (f r) x y z
        (i v) (j v) (l v)).coeff (i r + j r))
    A.det = B.det := by
  classical
  intro A B
  rw [Matrix.det_apply, Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  let grade (v : n) := i v + j v
  by_cases h : ∃ v, grade v < grade (σ v)
  · obtain ⟨v,hv⟩ := h
    have hz (b c d e : n → R) :
        row (σ v) ((scaledMonomial (a (σ v)) (b (σ v)) (c (σ v)) (d (σ v))
          (e (σ v)) (f (σ v)) x y z (i v) (j v) (l v)).coeff (grade (σ v))) = 0 := by
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (exactGrade ..).1 hv), map_zero]
    have hA : A (σ v) v = 0 := hz b c d e
    have hB : B (σ v) v = 0 := hz 0 0 0 0
    rw [Finset.prod_eq_zero (f:=fun i => A (σ i) i) (Finset.mem_univ v) hA,
      Finset.prod_eq_zero (f:=fun i => B (σ i) i) (Finset.mem_univ v) hB]
  · have hle (v : n) : grade (σ v) ≤ grade v := le_of_not_gt (fun hv => h ⟨v,hv⟩)
    have heq (v : n) : grade (σ v) = grade v := by
      apply le_antisymm (hle v)
      apply le_of_not_gt
      intro hlt
      have hh := Finset.sum_lt_sum (s := Finset.univ) (fun w _ => hle w)
        ⟨v,Finset.mem_univ _,hlt⟩
      exact (ne_of_lt hh) (Equiv.sum_comp σ grade)
    apply Finset.prod_congr rfl
    intro v _
    change row (σ v) ((scaledMonomial _ _ _ _ _ _ _ _ _ _ _ _).coeff (grade (σ v))) =
      row (σ v) ((scaledMonomial _ _ _ _ _ _ _ _ _ _ _ _).coeff (grade (σ v)))
    rw [heq, show grade v = i v+j v from rfl, (exactGrade ..).2, (exactGrade ..).2]

#print axioms exactGrade
#print axioms actual_selected_minor

end
end PaperI.RegularActualMixed
