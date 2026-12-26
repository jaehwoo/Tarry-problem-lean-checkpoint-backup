import LocalControl
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.ToLin
noncomputable section
namespace PaperII.Regular
open Finset Matrix

theorem D_add_tangent (F : Jet) (w z : Shift) :
    D F (w+z) = D F w + D F z := by
  ext i <;> simp only [D, diffL, diffQ, diffC, tensor_get, Prod.fst_add,
    Prod.snd_add, PiLp.add_apply, Pi.add_apply, mul_add, sum_add_distrib] <;> ring

theorem D_scale_tangent (F : Jet) (a : ℝ) (w : Shift) :
    D F (a • w) = a • D F w := by
  have shift (x y : ℝ) : x * (a * y) = a * (x*y) := by ring
  ext i <;> simp only [D, diffL, diffQ, diffC, tensor_get, Prod.smul_fst,
    Prod.smul_snd, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, shift, ← mul_add, ← Finset.mul_sum]

theorem dir_add (r : I → I → ℝ) (h u k v : V) :
    direction r (h+k) (u+v) = direction r h u + direction r k v := by
  refine Prod.ext ?_ ?_
  · rfl
  ext i j
  simp only [direction, Prod.snd_add, Pi.add_apply, nmat, PiLp.add_apply]
  split_ifs <;> ring

theorem dir_scale (r : I → I → ℝ) (a : ℝ) (h u : V) :
    direction r (a • h) (a • u) = a • direction r h u := by
  refine Prod.ext ?_ ?_
  · rfl
  ext i j
  simp only [direction, Prod.smul_snd, Pi.smul_apply, nmat, PiLp.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem J_add (d : I → ℝ) (r : I → I → ℝ) (F : Jet) (h u k v : V) :
    J d r F (h+k) (u+v) = J d r F h u + J d r F k v := by
  unfold J
  rw [dir_add,D_add_tangent]
  ext i
  rcases i with i|i|i|i|i <;> simp only [aug, tensor_get, PiLp.add_apply, Sum.elim_inl,
    Sum.elim_inr, Prod.fst_add, Prod.snd_add, omega, mul_add]
  split_ifs <;> ring

theorem J_scale (d : I → ℝ) (r : I → I → ℝ) (F : Jet) (a : ℝ) (h u : V) :
    J d r F (a • h) (a • u) = a • J d r F h u := by
  unfold J
  rw [dir_scale,D_scale_tangent]
  ext i
  rcases i with i|i|i|i|i <;> simp only [aug, tensor_get, PiLp.smul_apply, Sum.elim_inl,
    Sum.elim_inr, Prod.smul_fst, Prod.smul_snd, omega, smul_eq_mul]
  · ring
  · split_ifs <;> ring

abbrev Six := Fin (3+3) → ℝ
def tx (x : Six) : V := tensor fun i => x (Fin.castAdd 3 i)
def ux (x : Six) : V := tensor fun i => x (Fin.natAdd 3 i)

theorem tangent_sq (x : Six) : ‖tx x‖^2 + ‖ux x‖^2 = ‖tensor x‖^2 := by
  simp only [tx,ux,PiLp.norm_sq_eq_of_L2,tensor_get]
  exact (Fin.sum_univ_add (a := 3) (b := 3) (fun i => ‖x i‖^2)).symm

def JMap (d : I → ℝ) (r : I → I → ℝ) (F : Jet) : Six →ₗ[ℝ] (Out → ℝ) where
  toFun x i := J d r F (tx x) (ux x) i
  map_add' x y := by
    have ht : tx (x+y) = tx x + tx y := by ext; rfl
    have hu : ux (x+y) = ux x + ux y := by ext; rfl
    funext i
    simp only [ht,hu,J_add,Pi.add_apply,PiLp.add_apply]
  map_smul' a x := by
    have ht : tx (a • x) = a • tx x := by ext; rfl
    have hu : ux (a • x) = a • ux x := by ext; rfl
    funext i
    simp only [ht,hu,J_scale,Pi.smul_apply,PiLp.smul_apply,RingHom.id_apply]

def Jacobian (d : I → ℝ) (r : I → I → ℝ) (F : Jet) :=
  LinearMap.toMatrix' (JMap d r F)

theorem Jacobian_mul (d : I → ℝ) (r : I → I → ℝ) (F : Jet) (x : Six) :
    tensor (Jacobian d r F *ᵥ x) = J d r F (tx x) (ux x) := by
  rw [Jacobian, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  ext
  rfl
