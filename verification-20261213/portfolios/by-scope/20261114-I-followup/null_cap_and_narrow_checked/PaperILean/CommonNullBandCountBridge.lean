import PaperILean.CommonNullPaths

/-! Original indexed counts and genuine initial bridges on the individual
certified bands, with no change of the cell or its original labels. -/

namespace PaperI.CommonNullAssignment

open Set MeasureTheory
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ShortProjectionCaps

noncomputable section

theorem actual_corridor_original_index_count {ι : Type} [DecidableEq ι]
    {C E : Set Plane} {d : Plane → ℝ} {ws c CP τ T P Λ : ℝ}
    {labels piece : Finset ι} {rep : ι → Plane} {orig : ι → AffineMatrix}
    {ratePow rPow aPow fPow packPow : ℕ} (hP : 2≤P)
    (model : BandModelNeighborhoods labels rep orig E d P rPow aPow fPow)
    (packing : OriginalPacking labels orig Λ packPow)
    (W : ActualBandedCorridor C E d ws c CP τ T (P^ratePow))
    (hp : piece⊆labels) (hrep : ∀ i∈piece,rep i∈C) :
    let H := W.b-W.a
    let ell := flux (corridorResidual d W.left W.right) W.a W.b
    (piece.card : ℝ) ≤ P^(fPow*packPow+max rPow aPow+ratePow+6)*Λ*
      (1+H+ell+W.w₀+H*W.w₀) := by
  dsimp only
  let H := W.b-W.a
  let ell := flux (corridorResidual d W.left W.right) W.a W.b
  let A := volume.real (graphCorridor W.a W.b W.left W.right)
  let R := actualCorridorPerimeter d W.a W.b W.left W.right
  let U := P^ratePow
  let k := fPow*packPow+max rPow aPow+2
  have hp₀ : 0≤P := by linarith
  have hU : 1≤U := one_le_pow₀ (by linarith)
  have hC := bandModel_corridor_count hP model packing W.geometry hp
    (fun i hi => W.represented ▸ hrep i hi)
  have hG := (local_corridor_coframe_bounds W.geometry).2.2.2.2
  change A+R≤2*(H+ell)+12*W.w₀+(4+4*U)*H*W.w₀ at hG
  have hH : 0≤H := sub_nonneg.mpr W.geometry.hab.le
  have hEll : 0≤ell := intervalIntegral.integral_nonneg W.geometry.hab.le (fun _ _ => abs_nonneg _)
  have hw := W.geometry.hw₀
  have hM : 1+A+R≤16*U*(1+H+ell+W.w₀+H*W.w₀) := by
    have h₀ := mul_nonneg (show 0≤16*U-1 by linarith) (show 0≤(1:ℝ) by norm_num)
    have h₁ := mul_nonneg (show 0≤16*U-2 by linarith) hH
    have h₂ := mul_nonneg (show 0≤16*U-2 by linarith) hEll
    have h₃ := mul_nonneg (show 0≤16*U-12 by linarith) hw
    have h₄ := mul_nonneg (show 0≤16*U-(4+4*U) by linarith) (mul_nonneg hH hw)
    nlinarith only [hG,h₀,h₁,h₂,h₃,h₄]
  have h16 : (16:ℝ)≤P^4 := by
    simpa only [show (2:ℝ)^4=16 by norm_num] using pow_le_pow_left₀ (by norm_num) hP 4
  have hScale : 0≤1+H+ell+W.w₀+H*W.w₀ :=
    add_nonneg (by linarith) (mul_nonneg hH hw)
  calc
    _ ≤ P^k*Λ*(1+A+R) := hC
    _ ≤ P^k*Λ*(16*U*(1+H+ell+W.w₀+H*W.w₀)) :=
      mul_le_mul_of_nonneg_left hM (mul_nonneg (pow_nonneg hp₀ _) packing.nonnegative)
    _ ≤ P^k*Λ*(P^4*U*(1+H+ell+W.w₀+H*W.w₀)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h16 (by linarith)) hScale)
        (mul_nonneg (pow_nonneg hp₀ _) packing.nonnegative)
    _ = _ := by
      rw [show fPow*packPow+max rPow aPow+ratePow+6 = k+4+ratePow by dsimp [k]; omega,pow_add,pow_add]
      dsimp [U]
      ring

theorem actual_corridor_label_bridge {C E : Set Plane} {d : Plane → ℝ}
    {ws c CP τ T P L : ℝ} {ratePow : ℕ}
    (W : ActualBandedCorridor C E d ws c CP τ T (P^ratePow))
    (hP : 1≤P) (hL : 1≤L) {p : Plane} (hp : p∈C)
    (hW : 2*W.w₀≤L) :
    p.2∈Ioo W.a W.b ∧
      |corridorMid W.left W.right p.2-p.1|≤L ∧
      |d (corridorMid W.left W.right p.2,p.2)-d p|≤P^ratePow*L ∧
      IntrinsicReach E d p (corridorMid W.left W.right p.2,p.2) (3*L) := by
  have hp' := W.represented ▸ hp
  have hz := hp'.1
  have hSide : W.left p.2 < p.1 ∧ p.1 < W.right p.2 := hp'.2
  have hMid : corridorMid W.left W.right p.2∈Icc (W.left p.2) (W.right p.2) := by
    dsimp [corridorMid]
    exact ⟨by linarith [hSide.1,hSide.2],by linarith [hSide.1,hSide.2]⟩
  have hDist : |corridorMid W.left W.right p.2-p.1|≤L := by
    have hw := W.geometry.width_bound p.2 (Ioo_subset_Icc_self hz)
    change (W.right p.2-W.left p.2)/2≤2*W.w₀ at hw
    change |(W.left p.2+W.right p.2)/2-p.1|≤L
    exact abs_le.mpr ⟨by linarith [hSide.1,hSide.2],by linarith [hSide.1,hSide.2]⟩
  have hRaw := original_horizontal_bridge (d:=d) hp' (show |corridorMid W.left W.right p.2-p.1|<3*L by linarith)
  have hE : graphCorridor W.a W.b W.left W.right ⊆ E := fun _ hp =>
    W.geometry.in_outer ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  have hu := W.geometry.horizontal_difference p.2 hz p.1 (Ioo_subset_Icc_self hSide)
    (corridorMid W.left W.right p.2) hMid
  have hDiff : |d (corridorMid W.left W.right p.2,p.2)-d p|≤P^ratePow*L :=
    hu.trans (mul_le_mul_of_nonneg_left hDist (pow_nonneg (by linarith) _))
  exact ⟨hz,hDist,hDiff,reach_mono_set hE hRaw⟩

end

end PaperI.CommonNullAssignment
