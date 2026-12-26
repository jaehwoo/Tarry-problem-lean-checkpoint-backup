import Composition
noncomputable section
namespace PaperII.Regular
open Finset

def act (x : Shift) (v : Vec) : Vec := x.1 + linear x v

theorem act_formula (x : Shift) (v : Vec) (i : I) :
    act x v i = x.1 i + (v i + ∑ k, x.2 i k * v k) := by
  simp [act, linear, mat, add_mul, sum_add_distrib, ite_mul]

theorem act_zero (v : Vec) : act 0 v = v := by
  ext i
  simp [act_formula]

theorem act_inj (x y : Shift) (h : ∀ v, act x v = act y v) : x = y := by
  have ht : x.1 = y.1 := by
    ext i
    simpa [act_formula] using congrFun (h (0 : Vec)) i
  refine Prod.ext ht ?_
  ext i j
  have he := congrFun (h (fun k => if k = j then 1 else 0)) i
  simpa [act_formula, ht, mul_ite] using he

theorem cross_assoc (x y : Shift) (v : Vec) (i : I) :
    (∑ j, (∑ k, x.2 i k * y.2 k j) * v j) =
      ∑ k, x.2 i k * ∑ j, y.2 k j * v j := by
  simp only [sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem act_combine (x y : Shift) (v : Vec) :
    act (combine x y) v = act x (act y v) := by
  funext i
  simp only [act_formula, combine, add_mul, mul_add, sum_add_distrib, cross_assoc]
  ring

/-- Any invertible affine frame, so in particular a physical frame of
the form v ↦ c + O E v. The inverse is stored in the same coordinates. -/
structure Frame where
  fw : Shift
  bw : Shift
  left : Function.LeftInverse (act bw) (act fw)
  right : Function.RightInverse (act bw) (act fw)

def rel (F G : Frame) : Shift := combine F.bw G.fw

theorem rel_action (F G : Frame) (v : Vec) :
    act F.fw (act (rel F G) v) = act G.fw v := by
  rw [rel,act_combine,F.right _]

theorem rel_self (F : Frame) : rel F F = 0 := by
  apply act_inj
  intro v
  rw [rel, act_combine, act_zero, F.left _]

theorem rel_comp (F G H : Frame) : combine (rel F G) (rel G H) = rel F H := by
  apply act_inj
  intro v
  rw [act_combine]
  change act (combine F.bw G.fw) (act (rel G H) v) = _
  rw [act_combine, rel_action, rel, act_combine]

def neighborhood (F : Frame) (s : ℝ) : Set Frame := {G | ‖rel F G‖ ≤ s}

theorem step_back {F G : Frame} {s : ℝ} (hs : s ≤ 1/6) (h : G ∈ neighborhood F s) :
    F ∈ neighborhood G (2*s) :=
  inverse_containment (rel F G) (rel G F) s h hs ((rel_comp F G F).trans (rel_self F))

theorem step_forward {F G H : Frame} {s : ℝ} (hs : s ≤ 1)
    (h₁ : G ∈ neighborhood F s) (h₂ : H ∈ neighborhood G s) :
    H ∈ neighborhood F (5*s) := by
  have z := product_containment (rel F G) (rel G H) s h₁ h₂ hs
  rw [rel_comp] at z
  exact z

theorem separated_disjoint {F G : Frame} {a s : ℝ} (hs : s ≤ 1/6)
    (ha : 10*s < a) (h : a ≤ ‖rel F G‖) :
    Disjoint (neighborhood F s) (neighborhood G s) := by
  refine Set.disjoint_left.mpr fun H hF hG => ?_
  have hs' : 0 ≤ s := (norm_nonneg (rel F H)).trans hF
  have hf : H ∈ neighborhood F (2*s) := le_trans (show ‖rel F H‖ ≤ s from hF) (by linarith)
  have hb : ‖rel F G‖ ≤ 5*(2*s) := step_forward (by linarith) hf (step_back hs hG)
  linarith
