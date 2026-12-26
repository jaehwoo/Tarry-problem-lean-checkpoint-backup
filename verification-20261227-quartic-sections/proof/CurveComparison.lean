import IncPhysSingular
import PaperILean.RectangularSingularValues
import PaperILean.AnisotropicSkewBounds
import PaperILean.OriginalUpperIntegralBounds

/-! I1420–1424, I3247–3254, II5160. Transport the original three
physical sides through the correction of an actual label. Neither the
dyadic diagonal nor the upper-triangular coordinates are ordered. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.RegularSectionDifferential Set
open scoped Matrix Matrix.L2OpNorm Topology
namespace PaperII.CurveSection

private theorem step_norm {r : Gp} (hr : ‖r‖ ≤ 2) :
    ‖originalUpperLinearMatrix r‖ ≤ 96 ∧ ‖(originalUpperLinearMatrix r)⁻¹‖ ≤ 96 := by
  have h (u : Gp) (hu : ‖u‖ ≤ 32) : ‖originalUpperLinearMatrix u‖ ≤ 96 := by
    have hv (i : Fin 6) : |u i| ≤ 32 := (norm_le_pi_norm _ i).trans hu
    rw [show (96:ℝ) = 3*32 by norm_num]
    apply matrix_opNorm_le_three_mul_entry_bound _ _ (by norm_num)
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [originalUpperLinearMatrix,hv]
  refine ⟨h _ (hr.trans (by norm_num)),?_⟩
  have he : (originalUpperLinearMatrix r)⁻¹ = originalUpperLinearMatrix (originalUpperAffineInv r) := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [originalUpperLinearMatrix,originalUpperAffineInv,Matrix.mul_apply,Matrix.one_apply,
        Fin.sum_univ_three]
    ring
  rw [he]
  exact h _ ((originalUpperAffineInv_norm_bound _ 2 (by norm_num) hr).trans (by norm_num))

private theorem linear_comp (x r : Gp) :
    originalUpperLinearMatrix (originalUpperAffineComp x r) =
    originalUpperLinearMatrix x * originalUpperLinearMatrix r := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [originalUpperLinearMatrix,originalUpperAffineComp,Matrix.mul_apply,Fin.sum_univ_three] <;>
    ring

variable {k : ℕ} {L θ P a b : ℝ} {hL : 0 < L} {d : CoarseShapeIndex L hL}
    {j : AffineIndex (FineShapeIndex L 1 θ d.val)}
    {ℓ : Fin 3 → ℝ} {c : PhysicalSpace} {x : Gp} {A : Matrix (Fin 3) (Fin 3) ℝ}

theorem physical_comparison
    (hf : IncFrame.Data ℓ c (coarseIndexFrame L θ hL ⟨d,j⟩).val x A)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hP : 2 ≤ P) (F : CoefficientSpace k)
    (r : Gp) (hr : ‖r‖ ≤ 2) :
    ∀ i : Fin 3, P ^ (-(14:ℝ)) * d.val i ≤
      descendingSingularValues (augmentedPullback
        (FollowLabel.diagonalState ℓ F) (originalUpperAffineComp x r)).2.2 (Fin.rev i) ∧
      descendingSingularValues (augmentedPullback
        (FollowLabel.diagonalState ℓ F) (originalUpperAffineComp x r)).2.2 (Fin.rev i) ≤
          P ^ (14:ℝ) * d.val i := by
  obtain ⟨C,f,hC,hfpos,hf01,hf12,hfC,hfbound⟩ := hf.spectral hθ hθ1
  let T := originalUpperLinearMatrix r
  have hpos : 0 < (C.val*T).det := by
    rw [Matrix.det_mul, IncFrame.upper_det, mul_one]
    exact C.property
  let B : PositiveFrame := ⟨_,hpos⟩
  let e := fun i : Fin 3 => descendingSingularValues B.val (Fin.rev i)
  have he : HasFrameSingularValues B e := by
    exact ⟨Fin.revPerm.trans (singularValueOrder B.val),fun _ => rfl⟩
  have he01 : e 0 ≤ e 1 := descendingSingularValues_antitone B.val
    (by decide : Fin.rev (1:Fin 3) ≤ Fin.rev 0)
  have he12 : e 1 ≤ e 2 := descendingSingularValues_antitone B.val
    (by decide : Fin.rev (2:Fin 3) ≤ Fin.rev 1)
  have hback : C.val = B.val * T⁻¹ := by
    change C.val = C.val * T * T⁻¹
    have hT : IsUnit T.det := by rw [show T.det = 1 from IncFrame.upper_det r]; exact isUnit_one
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hT, Matrix.mul_one]
  have hfb := IncFrame.singular_product_le hfC he hf01 hf12 he01 he12
    (show B.val = C.val * T from rfl) (step_norm hr).1
  have heb := IncFrame.singular_product_le he hfC he01 he12 hf01 hf12 hback (step_norm hr).2
  have hstate : (augmentedPullback (FollowLabel.diagonalState ℓ F)
      (originalUpperAffineComp x r)).2.2 = B.val := by
    change Matrix.diagonal ℓ * originalUpperLinearMatrix (originalUpperAffineComp x r) = C.val * T
    rw [linear_comp,hC,Matrix.mul_assoc]
  have hP0 : 0 < P := by linarith
  have hpow : (768:ℝ) ≤ P ^ (14:ℝ) := by
    rw [show (14:ℝ) = ((14:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    exact (by norm_num : (768:ℝ) ≤ 2^14).trans (pow_le_pow_left₀ (by norm_num) hP 14)
  intro i
  rw [hstate,Real.rpow_neg hP0.le,inv_mul_le_iff₀ (Real.rpow_pos_of_pos hP0 _)]
  have hd := hfbound i
  have hepos := hasFrameSingularValues_pos B e he i
  change d.val i ≤ P^(14:ℝ)*e i ∧ e i ≤ P^(14:ℝ)*d.val i
  refine ⟨le_trans ?_ (mul_le_mul_of_nonneg_right hpow hepos.le),
    le_trans (hfb i) (mul_le_mul (by linarith : (96:ℝ) ≤ P^(14:ℝ)) hd.2
      (hfpos i).le (by positivity))⟩
  linarith only [hd.1, heb i]

theorem comparable_point
    (hf : IncFrame.Data ℓ c (coarseIndexFrame L θ hL ⟨d,j⟩).val x A)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hP : 2 ≤ P) (F : CoefficientSpace k)
    (g : ℝ → Gp)
    (hown : ∃ s ∈ Icc a b, ∃ r : Gp, ‖r‖ ≤ 1 ∧ g s = originalUpperAffineComp x r) :
    ∃ t ∈ Icc a b, ∀ i : Fin 3, P ^ (-(14:ℝ)) * d.val i ≤
      descendingSingularValues (augmentedPullback (FollowLabel.diagonalState ℓ F) (g t)).2.2
        (Fin.rev i) ∧
      descendingSingularValues (augmentedPullback (FollowLabel.diagonalState ℓ F) (g t)).2.2
        (Fin.rev i) ≤ P ^ (14:ℝ) * d.val i := by
  obtain ⟨s,hs,r,hr,he⟩ := hown
  refine ⟨s,hs,?_⟩
  rw [he]
  exact physical_comparison hf hθ hθ1 hP F r (hr.trans (by norm_num))

#print axioms physical_comparison
#print axioms comparable_point
end PaperII.CurveSection
