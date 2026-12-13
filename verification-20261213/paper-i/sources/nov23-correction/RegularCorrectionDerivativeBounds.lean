import RegularCorrectionActualSlice
import Mathlib.Topology.Order.Compact

noncomputable section
namespace PaperI.RegularCorrectionDerivative

open Matrix
open RegularSectionDifferential

private def outputInState {k s : ℕ}
    (rows : Fin s → AugmentedCoordinateIndex k) (columns : Fin s → Fin 6) (u : Fin s → ℝ) :
    AugmentedState k →ₗ[ℝ] (Fin s → ℝ) where
  toFun S := outputMap S rows columns u
  map_add' S T := by
    have h (g : Fin 6 → ℝ) : augmentedPullback (S + T) g =
        augmentedPullback S g + augmentedPullback T g := by
      rcases S with ⟨F,p,B⟩
      rcases T with ⟨G,q,C⟩
      simp [augmentedPullback, originalUpperCoefficientPullback, physicalPullback,
        Matrix.add_mulVec, Matrix.add_mul, add_add_add_comm]
    simp only [outputMap, h, map_add]
  map_smul' a S := by
    have h (g : Fin 6 → ℝ) : augmentedPullback (a • S) g = a • augmentedPullback S g := by
      rcases S with ⟨F,p,B⟩
      simp [augmentedPullback, originalUpperCoefficientPullback, physicalPullback,
        Matrix.smul_mulVec_assoc, Matrix.smul_mul, smul_add]
    simp only [outputMap, h, map_smul, RingHom.id_apply]

private def basisState {k : ℕ} (j : AugmentedCoordinateIndex k) : AugmentedState k := by
  classical
  exact (augmentedStateCoordinates k).symm (Pi.single j 1)

private theorem basis_sum {k : ℕ} (S : AugmentedState k) :
    (∑ j, augmentedStateCoordinates k S j • basisState j) = S := by
  classical
  apply (augmentedStateCoordinates k).injective
  simp only [map_sum, map_smul, basisState, LinearEquiv.apply_symm_apply]
  funext j
  simp only [Finset.sum_apply, ← Pi.single_smul', smul_eq_mul, mul_one]
  simp only [Pi.single_apply, Finset.sum_ite_eq, Finset.mem_univ, if_true]

private theorem state_coord_le {k : ℕ} (S : AugmentedState k) (j : AugmentedCoordinateIndex k) :
    |augmentedStateCoordinates k S j| ≤ augmentedStateNorm S := by
  classical
  apply (sq_le_sq₀ (abs_nonneg _) (augmentedStateNorm_nonneg _)).mp
  rw [sq_abs, augmentedStateNorm, coordinateL2Norm_sq]
  exact Finset.single_le_sum (f := fun i => (augmentedStateCoordinates k S i)^2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ j)

private theorem uniform_iteratedAux {k : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (out : AugmentedState k → E → F)
    (lin : E → AugmentedState k →ₗ[ℝ] F)
    (hlin : ∀ u S, lin u S = out S u) (hsmooth : ∀ S, ContDiff ℝ ⊤ (out S)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : AugmentedState k) (u : E), ‖u‖ ≤ 1 →
      ‖iteratedFDeriv ℝ n (out S) u‖ ≤ C * augmentedStateNorm S := by
  classical
  let f : AugmentedCoordinateIndex k → E → F := fun j => out (basisState j)
  have hSmooth (j : AugmentedCoordinateIndex k) : ContDiff ℝ ⊤ (f j) := hsmooth _
  let K : Set E := Metric.closedBall 0 1
  have hK : IsCompact K := isCompact_closedBall _ _
  have hK' : K.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hmax (j : AugmentedCoordinateIndex k) := hK.exists_isMaxOn hK'
    (((hSmooth j).continuous_iteratedFDeriv (show (n : WithTop ℕ∞) ≤ ⊤ from le_top)).norm.continuousOn)
  choose a ha hmax using hmax
  let Cj := fun j => ‖iteratedFDeriv ℝ n (f j) (a j)‖
  refine ⟨∑ j, Cj j, Finset.sum_nonneg (fun _ _ => norm_nonneg _), ?_⟩
  intro S u hu
  have huK : u ∈ K := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hu
  let c := augmentedStateCoordinates k S
  have hEq : out S = fun v => ∑ j, c j • f j v := by
    funext v
    have h := congrArg (lin v) (basis_sum S)
    simp only [map_sum, map_smul] at h
    simpa only [hlin, c, f] using h.symm
  have hs (j : AugmentedCoordinateIndex k) : ContDiff ℝ n (f j) :=
    (hSmooth j).of_le le_top
  rw [hEq, iteratedFDeriv_sum (fun j _ => (hs j).const_smul (c j)), Finset.sum_apply]
  simp_rw [iteratedFDeriv_const_smul_apply' ((hs _).contDiffAt)]
  calc
    _ ≤ ∑ j, ‖c j • iteratedFDeriv ℝ n (f j) u‖ := norm_sum_le _ _
    _ ≤ ∑ j, Cj j * augmentedStateNorm S := by
      apply Finset.sum_le_sum
      intro j _
      calc
        _ ≤ |c j| * ‖iteratedFDeriv ℝ n (f j) u‖ := by
          simpa only [Real.norm_eq_abs] using (iteratedFDeriv ℝ n (f j) u).opNorm_smul_le (c j)
        _ ≤ augmentedStateNorm S * Cj j :=
          mul_le_mul (state_coord_le S j) (hmax j huK) (norm_nonneg _) (augmentedStateNorm_nonneg _)
        _ = _ := mul_comm _ _
    _ = _ := by rw [Finset.sum_mul]

/-- The derivative bound grows linearly with the actual Euclidean state norm.
The constant is independent of the physical state and all its singular values. -/
theorem uniform_iteratedFDeriv_bound {k s : ℕ}
    (rows : Fin s → AugmentedCoordinateIndex k) (columns : Fin s → Fin 6) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : AugmentedState k) (u : Fin s → ℝ), ‖u‖ ≤ 1 →
      ‖iteratedFDeriv ℝ n (outputMap S rows columns) u‖ ≤ C * augmentedStateNorm S :=
  uniform_iteratedAux (fun S => outputMap S rows columns)
    (outputInState rows columns) (fun _ _ => rfl) (fun S => contDiff_outputMap S rows columns) n

open RegularCorrectionActualSlice

/-- Uniform Hessian bound with the Euclidean norms of the manuscript's slice. -/
theorem uniform_euclidean_hessian_bound {k s : ℕ}
    (rows : Fin s → AugmentedCoordinateIndex k) (columns : Fin s → Fin 6) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : AugmentedState k) (u : Slice s), ‖u‖ ≤ 1 →
      ‖fderiv ℝ (fderiv ℝ (euclideanOutputMap S rows columns)) u‖ ≤ C * augmentedStateNorm S := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin s => ℝ)
  obtain ⟨C, hC, hb⟩ := uniform_iteratedAux (fun S => euclideanOutputMap S rows columns)
    (fun u => e.symm.toLinearEquiv.toLinearMap.comp (outputInState rows columns (e u)))
    (fun _ _ => rfl) (fun S => contDiff_euclideanOutputMap S rows columns) 2
  refine ⟨C, hC, fun S u hu => ?_⟩
  apply le_trans _ (hb S u hu)
  let f := euclideanOutputMap S rows columns
  change ‖fderiv ℝ (fderiv ℝ f) u‖ ≤ ‖iteratedFDeriv ℝ 2 f u‖
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro w
  have he := (iteratedFDeriv ℝ 2 f u).le_opNorm (![v, w] : Fin 2 → Slice s)
  rw [iteratedFDeriv_two_apply] at he
  simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_assoc] using he

#print axioms uniform_iteratedFDeriv_bound
#print axioms uniform_euclidean_hessian_bound

end PaperI.RegularCorrectionDerivative
