import PaperILean.OriginalGaussRQCommonAssignment
import PaperILean.OriginalGaussRQIndexedPacking

/-! Fix an intrinsic window simultaneously below the chart continuation and
packing radii, uniformly in the physical singular values and absolute shear. -/
noncomputable section
namespace PaperI
open Set Metric MeasureTheory SectionIntervalTransport FixedDRelativeStage

theorem gauss_assignment_width_uniform {C L A C' L' A' : ℝ}
    (hC : 1 ≤ C) (hL : 1 ≤ L) (hA : 1 ≤ A)
    (hC' : 1 ≤ C') (hL' : 1 ≤ L') (hA' : 1 ≤ A') (B : ℕ) :
    ∃ c : ℕ, 0 < c ∧ ∀ (s : OriginalGaussWindowBounds) (K δ P : ℝ),
      2 ≤ P → 1 ≤ s.launchNorm → 1 ≤ K → s.launchNorm ≤ P^B → K ≤ P^B → (P^B)⁻¹ ≤ δ →
      let width := P^(-(c:ℝ))
      0 < width ∧ 4*width ≤ 1 ∧
      5*(4*width) ≤ gaussRQRadius C L A s K δ ∧ width < gaussRQRadius C' L' A' s K δ := by
  obtain ⟨b, hb⟩ := exists_nat_ge (max (max (max C L) A) (max (max C' L') A'))
  let e := max (max 1 b) B
  let c := 180*e+5
  refine ⟨c,by dsimp [c]; omega,?_⟩
  intro s K δ P hP hH hK hHU hKU hδ width
  let U := P^e
  have hp : 0 < P := by linarith
  have hP' : 1 ≤ P := by linarith
  have heB : B ≤ e := le_max_right _ _
  have he : 1 ≤ e := (le_max_left 1 b).trans (le_max_left _ _)
  have hU : 2 ≤ U := hP.trans ((pow_one P).symm.trans_le (pow_le_pow_right₀ hP' he))
  have hbU : (b : ℝ) ≤ U := by
    have hb₂ : (b : ℝ) ≤ (2:ℝ)^b := by exact_mod_cast (Nat.lt_two_pow_self (n := b)).le
    exact hb₂.trans ((pow_le_pow_left₀ (by norm_num) hP _).trans
      (pow_le_pow_right₀ hP' ((le_max_right 1 b).trans (le_max_left _ _))))
  have hUB : P^B ≤ U := pow_le_pow_right₀ hP' heB
  have hδ' : U⁻¹ ≤ δ := (inv_anti₀ (by positivity) hUB).trans hδ
  have hmax (X : ℝ) (hX : X ≤ max (max (max C L) A) (max (max C' L') A')) : X ≤ U :=
    hX.trans (hb.trans hbU)
  have hR := gauss_rq_radius_inverse_poly C L A s K δ U hU hC hL hA hH hK
    (hmax _ ((le_max_left C L).trans ((le_max_left _ _).trans (le_max_left _ _))))
    (hmax _ ((le_max_right C L).trans ((le_max_left _ _).trans (le_max_left _ _))))
    (hmax _ ((le_max_right _ _).trans (le_max_left _ _))) (hHU.trans hUB) (hKU.trans hUB) hδ'
  have hR' := gauss_rq_radius_inverse_poly C' L' A' s K δ U hU hC' hL' hA' hH hK
    (hmax _ ((le_max_left C' L').trans ((le_max_left _ _).trans (le_max_right _ _))))
    (hmax _ ((le_max_right C' L').trans ((le_max_left _ _).trans (le_max_right _ _))))
    (hmax _ ((le_max_right _ _).trans (le_max_right _ _))) (hHU.trans hUB) (hKU.trans hUB) hδ'
  have hwidth : width = (U^180 * P^5)⁻¹ := by
    dsimp only [width,c,U]
    rw [Real.rpow_neg hp.le,Real.rpow_natCast,pow_add,mul_comm 180 e,pow_mul]
  have hw : 0 < width := Real.rpow_pos_of_pos hp _
  have hP5 : (20:ℝ) ≤ P^5 := (by norm_num : (20:ℝ) ≤ 2^5).trans (pow_le_pow_left₀ (by norm_num) hP 5)
  have h20 : 20*width ≤ (U^180)⁻¹ := by
    rw [hwidth,mul_inv]
    calc
      20 * ((U^180)⁻¹ * (P^5)⁻¹) = (U^180)⁻¹*(20*(P^5)⁻¹) := by ring
      _ ≤ (U^180)⁻¹*1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [mul_inv_le_iff₀ (by positivity),one_mul]
        exact hP5
      _ = _ := mul_one _
  have hU180 : (U^180)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith) : 1 ≤ U^180)
  refine ⟨hw,by linarith only [hw,h20.trans hU180],?_,(by linarith only [hw,h20] : width < (U^180)⁻¹).trans_le hR'⟩
  exact (show 5*(4*width) ≤ _ from by linarith only [h20]).trans hR

theorem gauss_fixed_normalized_point {k n : ℕ} (F : CoefficientSpace k) (a w : OriginalGaussPlane) :
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm a = originalGaussProjection (originalGaussLiftFrame (n := n) F a w) := by
  apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
  ext i
  fin_cases i <;> rfl

private theorem gauss_matrix_entry_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |M i j| ≤ matrixFullHSNorm M := by
  apply (sq_le_sq₀ (abs_nonneg _) (matrixFullHSNorm_nonneg _)).mp
  rw [sq_abs,matrixFullHSNorm_sq]
  have h : (M i j)^2 ≤ ∑ j', (M i j')^2 :=
    Finset.single_le_sum (fun j' _ => sq_nonneg (M i j')) (Finset.mem_univ j)
  exact h.trans (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg (fun j' _ => sq_nonneg (M i' j')))
    (Finset.mem_univ i))

theorem gauss_chart_loss_of_relative_matrix (a b : Fin 6 → ℝ) :
    dist (originalGaussProjection b) (originalGaussProjection a) ≤ 2*relativeMatrixSize b a := by
  let g := originalUpperRelativeFrame a b
  have he : originalGaussProjection g = originalGaussProjection b-originalGaussProjection a :=
    originalGaussProjection_relative a b
  rw [dist_eq_norm,← he]
  have h₁ : |g 0| ≤ relativeMatrixSize b a := by
    rw [relativeMatrixSize_symm b a]
    exact (gauss_matrix_entry_le (originalAffineHomogeneousMatrix g) 0 1).trans
      (le_add_of_nonneg_right (matrixFullHSNorm_nonneg _))
  have h₂ : |g 5| ≤ relativeMatrixSize b a := by
    rw [relativeMatrixSize_symm b a]
    exact (gauss_matrix_entry_le (originalAffineHomogeneousMatrix g) 2 3).trans
      (le_add_of_nonneg_right (matrixFullHSNorm_nonneg _))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (relativeMatrixSize_nonneg _ _))).mp
  rw [← dist_zero_right]
  change dist ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![g 0,g 5])
    ((WithLp.equiv 2 (Fin 2 → ℝ)).symm (0 : Fin 2 → ℝ)) ^ 2 ≤ _
  rw [← planarSquaredDist_eq_dist_sq]
  change (g 0-0)^2+(g 5-0)^2 ≤ (2*relativeMatrixSize b a)^2
  have h₁' := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have h₂' := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at h₁' h₂'
  nlinarith only [h₁',h₂',sq_nonneg (relativeMatrixSize b a)]

end PaperI
