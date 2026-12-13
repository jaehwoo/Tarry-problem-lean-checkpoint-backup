import OriginalRegularPhase
import PaperILean.OrderedSingularBasis
import PaperILean.StoppedOrbitSingularValues

noncomputable section
open scoped Matrix InnerProductSpace
namespace PaperI.RegularClockThreshold

private theorem exists_tail_zero_coordinate {ι : Type*} [Fintype ι] (A : Matrix ι (Fin 6) ℝ) :
    ∃ x : EuclideanSpace ℝ (Fin 6), x ≠ 0 ∧ x 4 = 0 ∧
      ∀ j : Fin 6, j < 4 → ⟪orderedSingularBasis A j,x⟫_ℝ = 0 := by
  let e := orderedSingularBasis A
  let p : ℝ := e 4 4
  let q : ℝ := e 5 4
  by_cases hp : p = 0
  · refine ⟨e 4,?_,hp,fun j hj => e.inner_eq_zero (by omega : j ≠ 4)⟩
    intro hz
    have hn := e.norm_eq_one (4:Fin 6)
    rw [hz,norm_zero] at hn
    norm_num at hn
  · let x := q • e 4 - p • e 5
    have hx : ⟪e 5,x⟫_ℝ = -p := by
      dsimp only [x]
      rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,
        e.inner_eq_zero (by decide : (5 : Fin 6) ≠ 4),real_inner_self_eq_norm_sq,e.norm_eq_one]
      ring
    refine ⟨x,?_,?_,?_⟩
    · intro hz
      rw [hz,inner_zero_right] at hx
      exact hp (by linarith)
    · change q * p - p * q = 0
      ring
    · intro j hj
      change ⟪e j,q • e 4 - p • e 5⟫_ℝ = 0
      rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,
        e.inner_eq_zero (by omega : j ≠ 4),e.inner_eq_zero (by omega : j ≠ 5)]
      ring

theorem original_sigma_five {k : ℕ} (hk : 4≤k) (phys : PhysicalAffineData) :
    2 ≤ augmentedOrbitSingularValues k (quarticCoefficients hk,phys) 4 := by
  let A := augmentedOrbitMatrix k (quarticCoefficients hk,phys)
  obtain ⟨x,hx,hx4,htail⟩ := exists_tail_zero_coordinate A
  have hupper := ordered_singular_upper_bound_of_head_zero A 4 x htail
  have hnorm : ‖x‖ ^ 2 = x 0^2+x 1^2+x 2^2+x 3^2+x 5^2 := by
    simp only [PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs]
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
    change x 0^2+(x 1^2+(x 2^2+(x 3^2+(x 4^2+x 5^2)))) = _
    rw [hx4]
    ring
  have hlow := original_five_directions hk phys (fun i => x i) hx4
  rw [← hnorm,coordinateL2Norm_sq] at hlow
  have hsq : 4*‖x‖^2 ≤ ‖Matrix.toEuclideanLin A x‖^2 := by
    simpa only [PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs,Matrix.piLp_equiv_toEuclideanLin_apply] using hlow
  have hn := norm_pos_iff.mpr hx
  have hle : 2*‖x‖ ≤ ‖Matrix.toEuclideanLin A x‖ := by
    nlinarith [norm_nonneg (Matrix.toEuclideanLin A x)]
  exact (le_of_mul_le_mul_right (hle.trans hupper) hn)

theorem original_raw_cutoff_witness {k : ℕ} (hk : 4≤k) (c K : ℝ) (hc : 0<c) :
    ∃ N : ℝ, 2≤N ∧
      (∀ t∈Set.Icc (0:ℝ) N, AugmentedTranslationStopped 8 (quarticCoefficients hk,physicalData N t) ∧
        2 ≤ augmentedOrbitSingularValues k (quarticCoefficients hk,physicalData N t) 4 ∧
        ∀ q : PhysicalSpace,
          PaperI.phase (quarticCoefficients hk) ![flowX t (q 0) (q 1),flowY t (q 1),q 2] =
          PaperI.phase (quarticCoefficients hk) q) ∧
      ∀ T : ℝ, N≤T → K < (c/T^4)⁻¹ := by
  obtain ⟨N,hN,_,_,hloss⟩ := unbounded_raw_reciprocal hc K
  exact ⟨N,hN,fun t ht =>
    ⟨original_translation_stop hk hN ht,original_sigma_five hk _,fun q => original_invariance hk q t⟩,hloss⟩

end PaperI.RegularClockThreshold
