import PaperILean.OriginalUpperIntegralBounds
import PaperILean.OriginalGaussRelativeFrameIntegration
import PaperILean.OriginalUpperNormalPullback
import PaperILean.RelativeFrameCalculus

/-! Right-relative packing of labels corrected to a single point in an original
fixed triangular bin. The label count keeps multiplicities of representatives. -/

noncomputable section
open scoped Matrix Matrix.L2OpNorm
namespace PaperI.RegularCorrectionPacking

private theorem relative_mul (g r : Fin 6 → ℝ) :
    originalUpperRelativeFrame g (originalUpperAffineComp g r) = r := by
  unfold originalUpperRelativeFrame
  rw [← originalUpperAffineComp_assoc, (originalUpperAffineComp_inv g).1]
  ext i
  fin_cases i <;> simp [originalUpperAffineComp]

/-- When the corrected frames coincide, the uncorrected right-relative frame
is the first correction composed with the inverse of the second. -/
theorem relative_of_common_correction (g h r s : Fin 6 → ℝ)
    (hpoint : originalUpperAffineComp g r = originalUpperAffineComp h s) :
    originalUpperRelativeFrame g h = originalUpperAffineComp r (originalUpperAffineInv s) := by
  have hr : originalUpperRelativeFrame g (originalUpperAffineComp g r) = r := relative_mul g r
  have hs : originalUpperRelativeFrame (originalUpperAffineComp g r) h = originalUpperAffineInv s := by
    rw [hpoint, originalUpperRelativeFrame_reverse h (originalUpperAffineComp h s), relative_mul]
  rw [← hr, ← hs]
  ext i
  fin_cases i <;> simp [originalUpperRelativeFrame, originalUpperAffineComp,
    originalUpperAffineInv] <;> ring

/-- A unit coordinate ball for the corrections gives a universal bound on
all entries of both actual right-relative homogeneous matrices. -/
theorem relative_matrix_entries_of_common_correction (g h r s : Fin 6 → ℝ)
    (hpoint : originalUpperAffineComp g r = originalUpperAffineComp h s)
    (hr : ‖r‖ ≤ 1) (hs : ‖s‖ ≤ 1) :
    (∀ i j, |((originalAffineHomogeneousMatrix g)⁻¹ * originalAffineHomogeneousMatrix h) i j| ≤ 14) ∧
    (∀ i j, |((originalAffineHomogeneousMatrix h)⁻¹ * originalAffineHomogeneousMatrix g) i j| ≤ 14) := by
  have hinv (v : Fin 6 → ℝ) (hv : ‖v‖ ≤ 1) : ‖originalUpperAffineInv v‖ ≤ 4 := by
    simpa only [show (1 : ℝ) * (1 + 1)^2 = 4 by norm_num] using
      originalUpperAffineInv_norm_bound v 1 (by norm_num) hv
  have hrel (u v : Fin 6 → ℝ) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
      ‖originalUpperAffineComp u (originalUpperAffineInv v)‖ ≤ 13 := by
    have hum (i : Fin 6) : |u i| ≤ 1 := (norm_le_pi_norm _ _).trans hu
    have hvm (i : Fin 6) : |originalUpperAffineInv v i| ≤ 4 :=
      (norm_le_pi_norm _ _).trans (hinv v hv)
    have hsum (i : Fin 6) : |u i + originalUpperAffineInv v i| ≤ 5 :=
      (abs_add _ _).trans (by linarith [hum i, hvm i])
    have hprod (i j : Fin 6) : |u i * originalUpperAffineInv v j| ≤ 4 := by
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul (hum i) (hvm j) (abs_nonneg _) (by norm_num)
    have hthree (i j k : Fin 6) : |u i + originalUpperAffineInv v i + u j * originalUpperAffineInv v k| ≤ 9 :=
      (abs_add _ _).trans (by linarith [hsum i, hprod j k])
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 13)).mpr
    intro i
    fin_cases i
    · exact (hsum 0).trans (by norm_num)
    · exact (hthree 1 0 3).trans (by norm_num)
    · exact (abs_add _ _).trans (by linarith [hthree 2 0 4, hprod 1 5])
    · exact (hsum 3).trans (by norm_num)
    · exact (hthree 4 3 5).trans (by norm_num)
    · exact (hsum 5).trans (by norm_num)
  simpa only [show (1 : ℝ) + 13 = 14 by norm_num] using
    originalAffineRelativeMatrix_entry_bounds g h 13 13
    ((le_of_eq (congrArg norm (relative_of_common_correction g h r s hpoint))).trans (hrel r s hr hs))
    ((le_of_eq (congrArg norm (relative_of_common_correction h g s r hpoint.symm))).trans (hrel s r hs hr))

private theorem indexed_fiber_card_bound {ι κ : Type*} [DecidableEq κ]
    (J : Finset ι) (tag : ι → κ)
    (B : ℝ) (hB : 0 ≤ B)
    (hlocal : ∀ i ∈ J, ((J.filter (fun j => tag j = tag i)).card : ℝ) ≤ B)
    (q : κ) : ((J.filter (fun j => tag j = q)).card : ℝ) ≤ B := by
  by_cases h : (J.filter (fun j => tag j = q)).Nonempty
  · obtain ⟨i, hi⟩ := h
    obtain ⟨hiJ, hiq⟩ := Finset.mem_filter.mp hi
    simpa only [hiq] using hlocal i hiJ
  · simpa only [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, Nat.cast_zero] using hB

private theorem linear_inverse (a : Fin 6 → ℝ) :
    (originalUpperLinearMatrix a)⁻¹ = originalUpperLinearMatrix (originalUpperAffineInv a) := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [originalUpperLinearMatrix, originalUpperAffineInv, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply]
  all_goals ring

private theorem linear_relative (a b : Fin 6 → ℝ) :
    (originalUpperLinearMatrix a)⁻¹ * originalUpperLinearMatrix b =
      originalUpperLinearMatrix (originalUpperRelativeFrame a b) := by
  rw [linear_inverse]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [originalUpperLinearMatrix, originalUpperRelativeFrame, originalUpperAffineComp,
      originalUpperAffineInv, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

private theorem translation_relative (a b : Fin 6 → ℝ) :
    (originalUpperLinearMatrix a)⁻¹ *ᵥ (![b 2,b 4,b 5] - ![a 2,a 4,a 5]) =
      ![originalUpperRelativeFrame a b 2, originalUpperRelativeFrame a b 4,
        originalUpperRelativeFrame a b 5] := by
  rw [linear_inverse]
  ext i
  fin_cases i <;>
    simp [originalUpperLinearMatrix, originalUpperRelativeFrame, originalUpperAffineComp,
      originalUpperAffineInv, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

/-- The relative neighborhood from I305 uses the Euclidean operator norms
in both directions and the normalized translation. -/
def sourceRelativeRadius (g h : Fin 6 → ℝ) : ℝ :=
  max ‖(originalUpperLinearMatrix g)⁻¹ * originalUpperLinearMatrix h‖
    (max ‖((originalUpperLinearMatrix g)⁻¹ * originalUpperLinearMatrix h)⁻¹‖
      (physicalEuclideanNorm ((originalUpperLinearMatrix g)⁻¹ *ᵥ
        (![h 2,h 4,h 5] - ![g 2,g 4,g 5]))))

private theorem linear_norm_of_homogeneous_entries (v : Fin 6 → ℝ)
    (hv : ∀ a b, |originalAffineHomogeneousMatrix v a b| ≤ 14) :
    ‖originalUpperLinearMatrix v‖ ≤ 42 := by
  have hentry (a b : Fin 3) : |originalUpperLinearMatrix v a b| ≤ 14 := by
    have hh := hv a.castSucc b.castSucc
    fin_cases a <;> fin_cases b <;> exact hh
  apply (matrix_opNorm_le_fullHS _).trans
  apply (sq_le_sq₀ (matrixFullHSNorm_nonneg _) (by norm_num : (0 : ℝ) ≤ 42)).mp
  rw [matrixFullHSNorm_sq]
  calc
    _ ≤ ∑ _a : Fin 3, ∑ _b : Fin 3, (14 : ℝ)^2 := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hentry a b) 2
    _ = _ := by norm_num

private theorem translation_norm_of_homogeneous_entries (v : Fin 6 → ℝ)
    (hv : ∀ a b, |originalAffineHomogeneousMatrix v a b| ≤ 14) :
    physicalEuclideanNorm ![v 2,v 4,v 5] ≤ 42 := by
  have hentry (a : Fin 3) : |(![v 2,v 4,v 5] : Fin 3 → ℝ) a| ≤ 14 := by
    have hh := hv a.castSucc 3
    fin_cases a <;> exact hh
  apply (sq_le_sq₀ (physicalEuclideanNorm_nonneg _) (by norm_num : (0 : ℝ) ≤ 42)).mp
  rw [physicalEuclideanNorm, coordinateL2Norm_sq]
  calc
    _ ≤ ∑ _a : Fin 3, (14 : ℝ)^2 := by
      apply Finset.sum_le_sum
      intro a _
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hentry a) 2
    _ ≤ _ := by norm_num

/-- Uniform source relative radius, independent of the absolute frame and the
smallest physical singular value. -/
theorem source_relative_radius_of_common_correction (g h r s : Fin 6 → ℝ)
    (hpoint : originalUpperAffineComp g r = originalUpperAffineComp h s)
    (hr : ‖r‖ ≤ 1) (hs : ‖s‖ ≤ 1) : sourceRelativeRadius g h ≤ 42 := by
  obtain ⟨hf, hb⟩ := relative_matrix_entries_of_common_correction g h r s hpoint hr hs
  rw [originalAffineHomogeneousMatrix_relative] at hf hb
  have hlininv : ((originalUpperLinearMatrix g)⁻¹ * originalUpperLinearMatrix h)⁻¹ =
      originalUpperLinearMatrix (originalUpperRelativeFrame h g) := by
    rw [linear_relative, linear_inverse, ← originalUpperRelativeFrame_reverse]
  rw [sourceRelativeRadius, hlininv, linear_relative, translation_relative]
  exact max_le (linear_norm_of_homogeneous_entries _ hf)
    (max_le (linear_norm_of_homogeneous_entries _ hb) (translation_norm_of_homogeneous_entries _ hf))

/-- Packing of a single zero-dimensional cell at an original label, using the
local packing bound from I1338 specialized to the fixed radius 42. -/
theorem corrected_point_cell_packing {ι κ : Type*} [DecidableEq κ]
    (J : Finset ι) (g r : ι → Fin 6 → ℝ) (point : κ → Fin 6 → ℝ) (tag : ι → κ)
    (B : ℝ) (hB : 0 ≤ B)
    (hr : ∀ i ∈ J, ‖r i‖ ≤ 1)
    (hpoint : ∀ i ∈ J, originalUpperAffineComp (g i) (r i) = point (tag i))
    (hpack : ∀ i ∈ J, ((J.filter (fun j => sourceRelativeRadius (g i) (g j) ≤ 42)).card : ℝ) ≤ B)
    (q : κ) : ((J.filter (fun j => tag j = q)).card : ℝ) ≤ B := by
  apply indexed_fiber_card_bound J tag B hB _ q
  intro i hi
  apply le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (hpack i hi)
  intro j hj
  obtain ⟨hjJ, hjtag⟩ := Finset.mem_filter.mp hj
  refine Finset.mem_filter.mpr ⟨hjJ, ?_⟩
  apply source_relative_radius_of_common_correction _ _ _ _ _ (hr i hi) (hr j hjJ)
  rw [hpoint i hi, hpoint j hjJ, hjtag]

end PaperI.RegularCorrectionPacking

#print axioms PaperI.RegularCorrectionPacking.relative_of_common_correction
#print axioms PaperI.RegularCorrectionPacking.relative_matrix_entries_of_common_correction
#print axioms PaperI.RegularCorrectionPacking.source_relative_radius_of_common_correction
#print axioms PaperI.RegularCorrectionPacking.corrected_point_cell_packing
