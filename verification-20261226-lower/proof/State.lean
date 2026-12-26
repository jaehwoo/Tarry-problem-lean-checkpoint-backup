import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! Uniform local control of the actual cubic tensor jet in II157–166, II491–493.
The Euclidean array norm is the full Hilbert–Schmidt norm, with no multiplicity
discarded. Products use the maximum of their block norms. -/
noncomputable section
namespace PaperII.Regular
open Finset
abbrev I := Fin 3
abbrev V := EuclideanSpace ℝ I
abbrev M := EuclideanSpace ℝ (I × I)
abbrev T := EuclideanSpace ℝ (I × I × I)
abbrev Jet := V × M × T
abbrev Shift := (I → ℝ) × (I → I → ℝ)
def tensor {α : Type} [Fintype α] (f : α → ℝ) : EuclideanSpace ℝ α :=
  (WithLp.equiv 2 (α → ℝ)).symm f
@[simp] theorem tensor_get {α : Type} [Fintype α] (f : α → ℝ) (i : α) :
    tensor f i = f i := rfl
theorem smooth_get {E α : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype α]
    {f : E → EuclideanSpace ℝ α} (i : α) (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (fun x => f x i) := (contDiff_piLp 2).mp hf i

/-- Matrix of relative linear part is I + A, so the zero shift is the identity. -/
def mat (z : Shift) (i j : I) := (if i = j then (1 : ℝ) else 0) + z.2 i j

def pullL (F : Jet) (z : Shift) : V := tensor fun i =>
  ∑ a : I, mat z a i * (F.1 a + (∑ b : I, F.2.1 (a,b) * z.1 b) +
    ((∑ b : I, ∑ c : I, F.2.2 (a,b,c) * z.1 b * z.1 c) / 2))

def pullQ (F : Jet) (z : Shift) : M := tensor fun ij =>
  ∑ a : I, mat z a ij.1 * ∑ b : I, mat z b ij.2 *
    (F.2.1 (a,b) + ∑ c : I, F.2.2 (a,b,c) * z.1 c)

def pullC (F : Jet) (z : Shift) : T := tensor fun ijk =>
  ∑ a : I, mat z a ijk.1 * ∑ b : I, mat z b ijk.2.1 *
    ∑ c : I, mat z c ijk.2.2 * F.2.2 (a,b,c)

/-- Affine Taylor coefficients for z ↦ t + (I+A) z modulo constants.
The arrays represent derivatives, with 1/2 and 1/6 in the phase. -/
def pull (F : Jet) (z : Shift) : Jet := (pullL F z, pullQ F z, pullC F z)

theorem smooth_mat (a b : I) :
    ContDiff ℝ 1 (fun p : Jet × Shift => mat p.2 a b) := by
  unfold mat
  exact contDiff_const.add ((contDiff_apply_apply ℝ ℝ a b).comp contDiff_snd.snd)

theorem smooth_h (b : I) : ContDiff ℝ 1 (fun p : Jet × Shift => p.2.1 b) :=
  (contDiff_apply ℝ ℝ b).comp contDiff_snd.fst

theorem smooth_L : ContDiff ℝ 1 (fun p : Jet × Shift => pullL p.1 p.2) := by
  apply (contDiff_piLp 2).mpr
  intro i
  simp only [pullL, tensor_get]
  refine ContDiff.sum fun a _ => (smooth_mat a i).mul ?_
  refine ContDiff.add (ContDiff.add (smooth_get a contDiff_fst.fst) ?_) ?_
  · refine ContDiff.sum fun b _ => (smooth_get (a,b) contDiff_fst.snd.fst).mul (smooth_h b)
  · refine ContDiff.div_const (ContDiff.sum fun b _ => ContDiff.sum fun c _ => ?_) _
    exact ((smooth_get (a,b,c) contDiff_fst.snd.snd).mul (smooth_h b)).mul (smooth_h c)

theorem smooth_Q : ContDiff ℝ 1 (fun p : Jet × Shift => pullQ p.1 p.2) := by
  apply (contDiff_piLp 2).mpr
  intro i
  simp only [pullQ, tensor_get]
  refine ContDiff.sum fun a _ => (smooth_mat a i.1).mul ?_
  refine ContDiff.sum fun b _ => (smooth_mat b i.2).mul ?_
  refine ContDiff.add (smooth_get (a,b) contDiff_fst.snd.fst) ?_
  exact ContDiff.sum fun c _ => (smooth_get (a,b,c) contDiff_fst.snd.snd).mul (smooth_h c)

theorem smooth_C : ContDiff ℝ 1 (fun p : Jet × Shift => pullC p.1 p.2) := by
  apply (contDiff_piLp 2).mpr
  intro i
  simp only [pullC, tensor_get]
  refine ContDiff.sum fun a _ => (smooth_mat a i.1).mul ?_
  refine ContDiff.sum fun b _ => (smooth_mat b i.2.1).mul ?_
  refine ContDiff.sum fun c _ => (smooth_mat c i.2.2).mul ?_
  exact smooth_get (a,b,c) contDiff_fst.snd.snd

theorem smooth_pull : ContDiff ℝ 1 (fun p : Jet × Shift => pull p.1 p.2) :=
  smooth_L.prodMk (smooth_Q.prodMk smooth_C)

theorem pull_zero (F : Jet) : pull F 0 = F := by
  ext i <;> simp [pull, pullL, pullQ, pullC, mat, ite_mul]

theorem pull_smul (k : ℝ) (F : Jet) (z : Shift) :
    pull (k • F) z = k • pull F z := by
  have reshuffle (a b : ℝ) : a * (k * b) = k * (a * b) := by ring
  ext i <;> simp only [pull, pullL, pullQ, pullC, tensor_get, Prod.smul_fst,
    Prod.smul_snd, PiLp.smul_apply, smul_eq_mul]
  all_goals
    simp only [mul_assoc k, ← Finset.mul_sum, ← mul_add, mul_div_assoc, reshuffle]
