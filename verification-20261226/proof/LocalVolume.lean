import ActualTangents
import ThinSourcePacking
import ThinSourceNormalizer
import ThinDomain
import PaperILean.CorridorBandModelPacking
import PaperILean.ShortProjectionCapsPacking

/-! I917 and I924. A horizontal shear removes the absolute center slope
from the coframe estimate. It preserves the area of every horizontal slice. -/
noncomputable section
namespace PaperI.Incidence
open Set MeasureTheory BoundedCharacteristic CorridorBands ShortProjectionCaps ThinSource
open PaperII.QuarticConnection (tangentFrame)
open scoped Matrix Matrix.L2OpNorm ENNReal

theorem BinDomain.local_packing {d ℓ : Fin 3 → ℝ} {labels : Finset ℕ} {P Λ : ℝ}
    {fixed : ℕ → OriginalNets.Gp} (X : BinDomain d ℓ labels P Λ fixed) :
    OriginalPacking labels (originalAffineHomogeneousMatrix ∘ fixed) Λ 24 :=
  null_packing X.nonneg X.null

namespace LocalModel

def patch (p : Plane) (a w : ℝ) : Set Plane :=
  {q | q.1 ∈ Icc (p.1 + a*(q.2-p.2)) (p.1 + a*(q.2-p.2) + w) ∧ q.2 ∈ Icc p.2 (p.2+w)}

theorem patch_measurable (p : Plane) (a w : ℝ) : MeasurableSet (patch p a w) := by
  have h : Continuous fun q : Plane => p.1 + a*(q.2-p.2) := by fun_prop
  exact ((measurableSet_le h.measurable measurable_fst).inter
    (measurableSet_le measurable_fst (h.add continuous_const).measurable)).inter
    (measurableSet_Icc.preimage measurable_snd)

theorem patch_area (p : Plane) (a w : ℝ) (hw : 0 ≤ w) :
    volume (patch p a w) = ENNReal.ofReal (w*w) := by
  let T := Icc (0:ℝ) w ×ˢ Icc p.2 (p.2+w)
  have ht : MeasurableSet T := measurableSet_Icc.prod measurableSet_Icc
  rw [Measure.volume_eq_prod ℝ ℝ]
  calc
    _ = volume.prod volume T := by
      rw [Measure.prod_apply_symm (patch_measurable p a w),Measure.prod_apply_symm ht]
      apply lintegral_congr
      intro z
      by_cases hz : z ∈ Icc p.2 (p.2+w)
      · have he : (fun x => (x,z)) ⁻¹' patch p a w =
            Icc (p.1+a*(z-p.2)) (p.1+a*(z-p.2)+w) := by
          ext x
          exact and_iff_left hz
        have he' : (fun x => (x,z)) ⁻¹' T = Icc (0:ℝ) w := by
          ext x
          exact and_iff_left hz
        rw [he,he',Real.volume_Icc,Real.volume_Icc,add_sub_cancel_left,sub_zero]
      · have he : (fun x => (x,z)) ⁻¹' patch p a w = ∅ :=
          Set.not_nonempty_iff_eq_empty.mp (fun ⟨_,h⟩ => hz h.2)
        have he' : (fun x => (x,z)) ⁻¹' T = ∅ :=
          Set.not_nonempty_iff_eq_empty.mp (fun ⟨_,h⟩ => hz h.2)
        rw [he,he']
    _ = _ := by
      unfold T
      rw [Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,add_sub_cancel_left,sub_zero,
        ENNReal.ofReal_mul hw]

theorem frame_slope (g : Fin 6 → ℝ) :
    |g 3| ≤ ‖originalAffineHomogeneousMatrix g‖ := by
  let M := originalAffineHomogeneousMatrix g
  let v : Fin 4 → ℝ := ![0,0,1,0]
  have hv : coordinateL2Norm v = 1 := by
    have h : coordinateL2Norm v ^ 2 = 1 := by
      rw [coordinateL2Norm_sq]
      simp [Fin.sum_univ_succ,v]
    nlinarith only [h,coordinateL2Norm_nonneg v]
  have h := four_op M v
  rw [hv,mul_one] at h
  refine le_trans ?_ h
  have he : (M *ᵥ v) 1 = g 3 := by
    simp [M,originalAffineHomogeneousMatrix,Matrix.mulVec,dotProduct,v,Fin.sum_univ_succ]
  apply (sq_le_sq₀ (abs_nonneg _) (coordinateL2Norm_nonneg _)).mp
  rw [sq_abs,coordinateL2Norm_sq,← he]
  exact Finset.single_le_sum (f:=fun i => ((M *ᵥ v) i)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

theorem slope_diff (c d : Plane → ℝ) (p q : Plane) :
    |d q-d p| ≤ relativeFrameNorm (tangentFrame c d) p q := by
  have h := frame_slope (originalUpperRelativeFrame (tangentFrame c d p) (tangentFrame c d q))
  have he : originalUpperRelativeFrame (tangentFrame c d p) (tangentFrame c d q) 3 = d q - d p := by
    simp [originalUpperRelativeFrame,originalUpperAffineComp,originalUpperAffineInv,tangentFrame,sub_eq_add_neg,add_comm]
  rw [he] at h
  exact h

theorem original_transfer (g h r s : Fin 6 → ℝ) {U V : ℝ}
    (hu : ‖originalAffineHomogeneousMatrix r‖ ≤ U)
    (hw : ‖(originalAffineHomogeneousMatrix s)⁻¹‖ ≤ U)
    (hv : ‖originalAffineHomogeneousMatrix
      (originalUpperRelativeFrame (originalUpperAffineComp g r) (originalUpperAffineComp h s))‖ ≤ V) :
    matrixRelativeNorm (originalAffineHomogeneousMatrix g) (originalAffineHomogeneousMatrix h) ≤ U*V*U := by
  let M := originalAffineHomogeneousMatrix
  let B := (M (originalUpperAffineComp g r))⁻¹ * M (originalUpperAffineComp h s)
  have hb : ‖B‖ ≤ V := by
    unfold B M
    rw [originalAffineHomogeneousMatrix_relative]
    exact hv
  have he : (M g)⁻¹ * M h = M r * B * (M s)⁻¹ := by
    unfold B M
    rw [originalAffineHomogeneousMatrix_comp,originalAffineHomogeneousMatrix_comp,Matrix.mul_inv_rev]
    simp only [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (homogeneous_unit r),Matrix.one_mul]
    rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (homogeneous_unit s),Matrix.mul_one]
  change ‖(M g)⁻¹ * M h‖ ≤ _
  rw [he]
  exact (norm_mul_le _ _).trans (mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul hu hb (norm_nonneg _) ((norm_nonneg _).trans hu)))
    hw (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans hu) ((norm_nonneg _).trans hb)))

end LocalModel
#print axioms BinDomain.local_packing
#print axioms LocalModel.patch_area
#print axioms LocalModel.original_transfer
end PaperI.Incidence
