import Taylor
noncomputable section
namespace PaperII.Regular
open Finset

theorem expand (F : Jet) (h : Symmetric F) (x y : Vec) :
    phase F (x+y) - phase F x =
      L F y + Q F y x + C F y x x/2 +
      (Q F y y + C F y y x)/2 + C F y y y/6 := by
  have hL : L F (x+y) = L F x + L F y := by simp [L, add_mul, sum_add_distrib]
  have hQ : Q F (x+y) (x+y) = Q F x x + Q F y x + (Q F x y + Q F y y) := by
    simp only [Q, Pi.add_apply, add_mul, mul_add, sum_add_distrib]
  have hC : C F (x+y) (x+y) (x+y) =
      C F x x x + C F y x x + (C F x y x + C F y y x) +
      (C F x x y + C F y x y + (C F x y y + C F y y y)) := by
    simp only [C, Pi.add_apply, add_mul, mul_add, sum_add_distrib]
  unfold phase
  rw [hL, hQ, hC, h.1 x y, h.2.2 x x y, h.2.1 x y x, h.2.1 x y y, h.2.2 y x y]
  ring

theorem pull_phase (F : Jet) (h : Symmetric F) (t : Shift) (x : Vec) :
    phase (pull F t) x = phase F (t.1 + linear t x) - phase F t.1 := by
  rw [expand F h, phase, pull_linear, pull_quadratic, pull_cubic]

theorem pull_symmetric (F : Jet) (h : Symmetric F) (t : Shift) :
    Symmetric (pull F t) := by
  refine ⟨fun x y => ?_, fun x y z => ?_, fun x y z => ?_⟩
  · rw [pull_quadratic, pull_quadratic, h.1 (linear t x), h.2.1 (linear t x)]
  · rw [pull_cubic, pull_cubic, h.2.1 (linear t x)]
  · rw [pull_cubic, pull_cubic, h.2.2 (linear t x)]

#print axioms pull_phase
#print axioms pull_symmetric
