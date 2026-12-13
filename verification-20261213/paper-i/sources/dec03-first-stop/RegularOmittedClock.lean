import PaperILean.RegularSectionDifferential
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The nonvanishing of the actual omitted body coordinate in Paper I, I1428.
The level identity and the ordinary-coordinate chart identity are germs. -/

namespace PaperI.RegularOmittedClock

open Filter Matrix RegularSectionDifferential
open scoped Topology

private theorem body_ne_zero_of_tangent_ne_zero
    (g v : Fin 6 → ℝ) (hv : v ≠ 0) : originalAffineBodyCoordinates g v ≠ 0 := by
  intro hb
  have h := originalUpperBodyVelocity_body g v
  rw [hb] at h
  apply hv
  rw [← h]
  ext j
  fin_cases j <;> simp [originalUpperBodyVelocity]

set_option maxRecDepth 8000 in
private theorem omitted_ne_zero_of_kernel {ι : Type*} (R : Matrix ι (Fin 6) ℝ)
    (rows : Fin 5 → ι) (omitted : Fin 6) (b : Fin 6 → ℝ)
    (hpivot : (R.submatrix rows omitted.succAbove).det ≠ 0)
    (hz : ∀ i, (R *ᵥ b) (rows i) = 0) (hb : b ≠ 0) : b omitted ≠ 0 := by
  intro ho
  let A : Matrix (Fin 5) (Fin 5) ℝ := R.submatrix rows omitted.succAbove
  have hdet : A.det ≠ 0 := hpivot
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  have hinj : Function.Injective A.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr (A.isUnit_iff_isUnit_det.mpr hunit)
  have hker : A *ᵥ (fun i => b (omitted.succAbove i)) = 0 := by
    funext i
    have h := hz i
    change (∑ j : Fin 6, R (rows i) j * b j) = 0 at h
    rw [Fin.sum_univ_succAbove _ omitted, ho, mul_zero, zero_add] at h
    exact h
  have hzero : (fun i => b (omitted.succAbove i)) = 0 :=
    hinj (hker.trans (Matrix.mulVec_zero A).symm)
  apply hb
  funext j
  by_cases hj : j = omitted
  · simpa [hj] using ho
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
    exact congrFun hzero i

/-- On a regular five-output level, a nonzero ordinary tangent has nonzero
omitted body coordinate. The determinant is evaluated at the actual pulled-back state. -/
theorem omitted_body_ne_zero {k : ℕ} (S : AugmentedState k)
    (rows : Fin 5 → AugmentedCoordinateIndex k) (omitted : Fin 6) (q : Fin 5 → ℝ)
    (g : ℝ → Fin 6 → ℝ) (v : Fin 6 → ℝ) (s : ℝ) (hg : HasDerivAt g v s)
    (hv : v ≠ 0)
    (hlevel : ∀ᶠ u in 𝓝 s, ∀ i,
      augmentedStateCoordinates k (augmentedPullback S (g u)) (rows i) = q i)
    (hpivot : ((augmentedOrbitMatrix k (augmentedPullback S (g s))).submatrix
      rows omitted.succAbove).det ≠ 0) :
    originalAffineBodyCoordinates (g s) v omitted ≠ 0 := by
  apply omitted_ne_zero_of_kernel _ rows omitted _ hpivot _ (body_ne_zero_of_tangent_ne_zero _ _ hv)
  intro i
  have h := (hasDerivAt_pi.mp (coordinates_hasDerivAt_body S g v s hg)) (rows i)
  exact h.unique ((hasDerivAt_const s (q i)).congr_of_eventuallyEq
    (hlevel.mono fun _ hu => hu i))

/-- The chart coordinate s is ordinary and can differ from the omitted generator.
The germ identity forces unit ordinary tangent component, including at coordinate ties. -/
theorem omitted_body_ne_zero_on_ordinary_graph {k : ℕ} (S : AugmentedState k)
    (rows : Fin 5 → AugmentedCoordinateIndex k) (omitted coord : Fin 6) (q : Fin 5 → ℝ)
    (g : ℝ → Fin 6 → ℝ) (v : Fin 6 → ℝ) (s : ℝ) (hg : HasDerivAt g v s)
    (hcoord : ∀ᶠ u in 𝓝 s, g u coord = u)
    (hlevel : ∀ᶠ u in 𝓝 s, ∀ i,
      augmentedStateCoordinates k (augmentedPullback S (g u)) (rows i) = q i)
    (hpivot : ((augmentedOrbitMatrix k (augmentedPullback S (g s))).submatrix
      rows omitted.succAbove).det ≠ 0) :
    originalAffineBodyCoordinates (g s) v omitted ≠ 0 := by
  apply omitted_body_ne_zero S rows omitted q g v s hg _ hlevel hpivot
  have h : v coord = 1 :=
    ((hasDerivAt_pi.mp hg) coord).unique ((hasDerivAt_id s).congr_of_eventuallyEq hcoord)
  intro hv
  simp [hv] at h

#print axioms omitted_body_ne_zero
#print axioms omitted_body_ne_zero_on_ordinary_graph

end PaperI.RegularOmittedClock
