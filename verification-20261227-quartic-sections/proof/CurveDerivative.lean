import CurveWhitney
import PaperILean.RegularSectionDifferential
import IncFrameData

/-! I1428–1432 and I3247–3254. The complete augmented derivative on
the original curve. The constant for the enlargement and the dimension
are absorbed before the scale, label, and curve are fixed. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.RegularSectionDifferential Set
namespace PaperII.CurveSection

noncomputable local instance : NormedAddCommGroup (Matrix (Fin 3) (Fin 3) ℝ) :=
  Matrix.normedAddCommGroup
noncomputable local instance : NormedSpace ℝ (Matrix (Fin 3) (Fin 3) ℝ) :=
  Matrix.normedSpace

def MonotoneRows {k : ℕ} (S : AugmentedState k) (g : ℝ → Gp) (a b δ : ℝ) : Prop :=
  ∀ i : AugmentedCoordinateIndex k,
    let v := fun t => augmentedStateCoordinates k (deriv (fun u => augmentedPullback S (g u)) t) i
    MonotoneOn v (enlarged a b δ) ∨ AntitoneOn v (enlarged a b δ)

private theorem rows {k : ℕ} {S : AugmentedState k} {g : ℝ → Gp}
    {t : ℝ} (hg : DifferentiableAt ℝ g t) (i : AugmentedCoordinateIndex k) :
    HasDerivAt (fun u => augmentedStateCoordinates k (augmentedPullback S (g u)) i)
      (augmentedStateCoordinates k (deriv (fun u => augmentedPullback S (g u)) t) i) t := by
  let A := (augmentedStateCoordinates k).toLinearMap.toContinuousLinearMap
  have h := augmentedPullback_hasDerivAt_body S g _ t hg.hasDerivAt
  exact hasDerivAt_pi.mp (A.hasFDerivAt.comp_hasDerivAt t h.differentiableAt.hasDerivAt) i

theorem derivative (k : ℕ) (Cw δ : ℝ) (hδ : 0 < δ) :
    ∃ Ca : ℝ, ∀ (P a b : ℝ) (S : AugmentedState k) (g : ℝ → Gp),
      2 ≤ P → a < b →
      (∀ t ∈ enlarged a b δ, DifferentiableAt ℝ g t) →
      (∀ t ∈ enlarged a b δ, augmentedStateNorm (augmentedPullback S (g t)) ≤ P^Cw) →
      MonotoneRows S g a b δ →
      ∀ t ∈ Icc a b, augmentedStateNorm (deriv (fun u => augmentedPullback S (g u)) t)
        ≤ P^Ca / (b-a) := by
  let K := Real.sqrt (Fintype.card (AugmentedCoordinateIndex k) : ℝ)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (K * (4/δ)) (show (1:ℝ) < 2 by norm_num)
  refine ⟨(n:ℝ)+Cw,?_⟩
  intro P a b S g hP hab hg hw hm t ht
  have hP0 : 0 < P := by linarith
  have hba := sub_pos.mpr hab
  let Y := fun u => augmentedPullback S (g u)
  have hrow (i : AugmentedCoordinateIndex k) :
      |augmentedStateCoordinates k (deriv Y t) i| ≤ (4/δ)*P^Cw/(b-a) := by
    refine whitney (fun u => augmentedStateCoordinates k (Y u) i)
      (fun u => augmentedStateCoordinates k (deriv Y u) i) hab hδ
      (fun u hu => rows (hg u hu) i) ?_ (hm i) t ht
    intro u hu
    exact (abs_le_sqrt_sum_sq _ i).trans (hw u hu)
  refine (coordinateL2Norm_le_of_component_bound _ _ (by positivity) hrow).trans ?_
  rw [← mul_div_assoc, ← mul_assoc, Real.rpow_add hP0, Real.rpow_natCast]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (hn.le.trans (pow_le_pow_left₀ (by norm_num) hP n)) (Real.rpow_nonneg hP0.le _)) hba.le

#print axioms derivative
end PaperII.CurveSection
