import SXMinor
import SXVolume

/-! Use a common determinant loss for the small three-state cubic
constant and the larger four-state constants. At Pa only the z-mixing
terms require the stronger bound. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.SVChart (diagonalState RightMove common_left_minor moved_gram)
namespace PaperII.SRChart

def Close : (c : Model) → ℝ → ℝ → (Fin c.m → Gp) → Prop
  | .Mf, δ, _, h =>
      (∀ t, |h t 0 - modelStates .Mf t 0| ≤ δ) ∧
      (∀ t, |h t 5 - modelStates .Mf t 5| ≤ δ)
  | .Pf, δ, B, h =>
      (∀ t, |h t 0| ≤ δ^2/B) ∧
      (∀ t, |h t 1 - modelStates .Pf t 1| ≤ δ) ∧
      (∀ t, |h t 2 - modelStates .Pf t 2| ≤ δ) ∧
      (∀ t, |h t 3| ≤ B) ∧ (∀ t, |h t 4| ≤ B) ∧
      (∀ t, |h t 5 - modelStates .Pf t 5| ≤ δ)
  | .Pa, ε, B, h => ∀ t, |h t 0 - 2*(t.val:ℝ)| ≤ ε ∧ |h t 1| ≤ ε^2/B ∧
      |h t 2 - (t.val:ℝ)^2| ≤ ε ∧ |h t 3| ≤ ε^2/B ∧ |h t 4 - (t.val:ℝ)| ≤ ε ∧ |h t 5| ≤ B
  | m, ε, _, h => ∀ t i, |h t i - modelStates m t i| ≤ ε

def Margin (c : Model) (k : ℕ) :=
  ∀ P : ℝ, 2 ≤ P → ∀ B : ℝ, 0 < B → ∀ h : Fin c.m → Gp,
    Close c (P^k)⁻¹ B h → expected c / 2 ≤ |(minorMatrix c h).det|

variable {x y z : ℝ}

theorem factorPa (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    |Model.factor .Pa x y z| = |x|^80*|y|^71 := by
  have he : Model.factor .Pa x y z = x^80*y^71 := by
    change x^126*y^126*z^126 / (x^46*y^55*z^126) = _
    field_simp
    ring
  rw [he,abs_mul,abs_pow,abs_pow]

theorem factorCe (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    |Model.factor .Ce x y z| = |x|^80*|y|^77/|z|^57 := by
  have he : Model.factor .Ce x y z = x^80*y^77/z^57 := by
    change x^126*y^126*z^126 / (x^46*y^49*z^183) = _
    field_simp
    ring
  rw [he,abs_div,abs_mul,abs_pow,abs_pow,abs_pow]

theorem half_model (c : Model) : 1 ≤ 2^150 * (expected c / 2) := by
  cases c <;> norm_num [expected,expectedQ]

def signedNodes (c : Model) (x y z : ℝ) (h : Fin c.m → Gp) (l : Gp) : Tuple (c.m-1) :=
  fun i => originalUpperAffineComp l
    (asTuple c (fun t => diagonalState ![x,y,z] (h t)) i)

def Signed (c : Model) (k a : ℕ) (P Δ : ℝ) (p : Tuple (c.m-1)) :=
  ∃ (x y z B : ℝ) (h : Fin c.m → Gp) (l : Gp),
    x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ 0 < B ∧ Close c (P^k)⁻¹ B h ∧
    Δ*2^150 ≤ |c.factor x y z| ∧ ∀ i, RightMove (P^a) (p i) (signedNodes c x y z h l i)

#print axioms factorPa
#print axioms factorCe
#print axioms half_model
end PaperII.SRChart
