import AMinor
import TSigned

/-! Use a common determinant loss for the small three-state cubic
constant and the larger four-state constants. At Pa only the z-mixing
terms require the stronger bound. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (diagonalState RightMove common_left_minor moved_gram)
namespace PaperII.AChart

def Close : (c : Model) → ℝ → ℝ → (Fin c.m → Gp) → Prop
  | .Pa, ε, B, h => ∀ t, |h t 0 - 2*(t.val:ℝ)| ≤ ε ∧ |h t 1| ≤ ε^2/B ∧
      |h t 2 - (t.val:ℝ)^2| ≤ ε ∧ |h t 3| ≤ ε^2/B ∧ |h t 4 - (t.val:ℝ)| ≤ ε ∧ |h t 5| ≤ B
  | m, ε, _, h => ∀ t i, |h t i - modelStates m t i| ≤ ε

def Margin (c : Model) (k : ℕ) :=
  ∀ P : ℝ, 2 ≤ P → ∀ B : ℝ, 0 < B → ∀ h : Fin c.m → Gp,
    Close c (P^k)⁻¹ B h → expected c / 2 ≤ |(minorMatrix c h).det|

variable {x y z : ℝ}

theorem factorPa (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    |Model.factor .Pa x y z| = |x|^31*|y|^4 := by
  have he : Model.factor .Pa x y z = x^31*y^4 := by
    change x^35*y^35*z^35 / (x^4*y^31*z^35) = _
    field_simp
    ring
  rw [he,abs_mul,abs_pow,abs_pow]

theorem factorCe (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    |Model.factor .Ce x y z| = |x|^29*|y|^14/|z|^16 := by
  have he : Model.factor .Ce x y z = x^29*y^14/z^16 := by
    change x^35*y^35*z^35 / (x^6*y^21*z^51) = _
    field_simp
    ring
  rw [he,abs_div,abs_mul,abs_pow,abs_pow,abs_pow]

theorem half_model (c : Model) : 1 ≤ 2^42 * (expected c / 2) := by
  cases c <;> norm_num [expected,expectedQ]

def signedNodes (c : Model) (x y z : ℝ) (h : Fin c.m → Gp) (l : Gp) : Tuple (c.m-1) :=
  fun i => originalUpperAffineComp l
    (asTuple c (fun t => diagonalState ![x,y,z] (h t)) i)

def Signed (c : Model) (k a : ℕ) (P Δ : ℝ) (p : Tuple (c.m-1)) :=
  ∃ (x y z B : ℝ) (h : Fin c.m → Gp) (l : Gp),
    x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ 0 < B ∧ Close c (P^k)⁻¹ B h ∧
    Δ*2^42 ≤ |c.factor x y z| ∧ ∀ i, RightMove (P^a) (p i) (signedNodes c x y z h l i)

#print axioms factorPa
#print axioms factorCe
#print axioms half_model
end PaperII.AChart
