import State
noncomputable section
namespace PaperII.Regular
open Finset
abbrev Vec := I → ℝ
def L (F : Jet) (x : Vec) := ∑ i, x i * F.1 i
def Q (F : Jet) (x y : Vec) := ∑ i, x i * ∑ j, y j * F.2.1 (i,j)
def C (F : Jet) (x y z : Vec) := ∑ i, x i * ∑ j, y j * ∑ k, z k * F.2.2 (i,j,k)
def Symmetric (F : Jet) : Prop :=
  (∀ x y, Q F x y = Q F y x) ∧
  (∀ x y z, C F x y z = C F y x z) ∧
  (∀ x y z, C F x y z = C F x z y)
def phase (F : Jet) (x : Vec) := L F x + Q F x x / 2 + C F x x x / 6

def linear (t : Shift) (x : Vec) : Vec := fun a => ∑ i, mat t a i * x i

theorem mat_contract (t : Shift) (x : Vec) (v : I → ℝ) :
    (∑ i, x i * ∑ a, mat t a i * v a) = ∑ a, linear t x a * v a := by
  simp only [linear, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => by ring

theorem pull_linear (F : Jet) (t : Shift) (x : Vec) :
    L (pull F t) x = L F (linear t x) + Q F (linear t x) t.1 +
    C F (linear t x) t.1 t.1 / 2 := by
  simp only [L, pull, pullL, tensor_get]
  rw [mat_contract]
  simp only [Q, C, mul_add, sum_add_distrib, Finset.sum_div, mul_div_assoc, mul_sum]
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·) rfl
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

theorem pass (x : Vec) (v : I → I → ℝ) :
    (∑ j, x j * ∑ i, v i j) = ∑ i, ∑ j, x j * v i j := by
  simp only [mul_sum]
  exact sum_comm

theorem pass_mul (x : Vec) (c : ℝ) (v : I → ℝ) :
    (∑ j, x j * (c * v j)) = c * ∑ j, x j * v j := by
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem pull_quadratic (F : Jet) (t : Shift) (x y : Vec) :
    Q (pull F t) x y = Q F (linear t x) (linear t y) +
      C F (linear t x) (linear t y) t.1 := by
  simp only [Q, pull, pullQ, tensor_get]
  conv_lhs =>
    arg 2; ext i; arg 2
    rw [pass]
    arg 2; ext a
    rw [pass_mul, mat_contract]
  rw [mat_contract]
  simp only [C, mul_add, sum_add_distrib, mul_sum]
  apply congrArg₂ (· + ·) rfl
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

theorem pull_cubic (F : Jet) (t : Shift) (x y z : Vec) :
    C (pull F t) x y z = C F (linear t x) (linear t y) (linear t z) := by
  simp only [C, pull, pullC, tensor_get]
  conv_lhs =>
    arg 2; ext i; arg 2; arg 2; ext j; arg 2
    rw [pass]
    arg 2; ext a
    rw [pass_mul]
    arg 2
    rw [pass]
    arg 2; ext b
    rw [pass_mul, mat_contract]
  conv_lhs =>
    arg 2; ext i; arg 2
    rw [pass]
    arg 2; ext a
    rw [pass_mul, mat_contract]
  rw [mat_contract]
