import PaperILean.CommonNullBandCountBridge
import PaperILean.CommonNullNarrowCertificate

/-! The band packing estimates and width comparisons before the branch
certificates are constructed. -/

namespace PaperI.CommonNullAssignment

open Set MeasureTheory
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ShortProjectionCaps

noncomputable section

structure SignedCorridorData {C E : Set Plane} {d : Plane → ℝ}
    {ws c CP τ T U : ℝ} (W : ActualBandedCorridor C E d ws c CP τ T U) (m : ℝ) where
  positive : Bool
  signed : ∀ z∈Ioo W.a W.b,
    residualSign (transverseResidual (corridorMid W.left W.right) d z) positive ∧
      1≤|transverseResidual (corridorMid W.left W.right) d z|
  integral : IntervalIntegrable (transverseResidual (corridorMid W.left W.right) d) volume W.a W.b
  long : let ell := flux (transverseResidual (corridorMid W.left W.right) d) W.a W.b
    1≤ell ∧ max m ell≤(m/τ)*ell ∧ 2*W.w₀≤max m ell ∧
      1+(W.b-W.a)+ell+W.w₀+(W.b-W.a)*W.w₀≤5*m*ell

theorem actual_signed_band_route {C E : Set Plane} {d : Plane → ℝ}
    {ws c CP τ T U m : ℝ} (W : ActualBandedCorridor C E d ws c CP τ T U)
    (hτ : 1≤τ) (hm : τ≤m) (hH : τ≤W.b-W.a)
    (hws : 2*ws≤m) (hCP : 2≤CP)
    (hRoute : (∃ b,W.index=.small (.high b)) ∨ (∃ n b,W.index=.large n (.high b))) :
    Nonempty (SignedCorridorData W m) := by
  let hI := actual_band_residual_integrable W
  have hτ₀ : 0≤τ := by linarith
  rcases hRoute with ⟨b,hidx⟩ | ⟨n,b,hidx⟩
  · have hw : W.w₀=ws := by rw [W.width_scale,hidx]
    have hBand (z : ℝ) (hz : z∈Ioo W.a W.b) :
        smallResidual (corridorResidual d W.left W.right z) (.high b) := by
      have hh := W.exact_band z hz
      rw [hidx] at hh
      exact hh.2
    have hPack := narrow_collar_estimates hτ hm hH (show W.w₀≤m by
      rw [hw]
      linarith [W.geometry.hw₀,hw]) hI hBand
    have hEll : 1≤flux (corridorResidual d W.left W.right) W.a W.b :=
      hτ.trans (hH.trans hPack.vertical_le_flux)
    refine ⟨⟨b,?_,hI,⟨hEll,hPack.scale_comparison.2,?_,hPack.packing_input⟩⟩⟩
    · intro z hz
      have hh := hBand z hz
      exact ⟨hh.2,hh.1.le⟩
    · rw [hw]
      exact hws.trans (le_max_left _ _)
  · have hw : W.w₀=ws*2^n := by rw [W.width_scale,hidx]
    have hBand (z : ℝ) (hz : z∈Ioo W.a W.b) :
        largeResidual (residualLow c W.w₀ T) (residualHigh CP W.w₀ τ)
          (corridorResidual d W.left W.right z) (.high b) := by
      have hh := W.exact_band z hz
      rw [hidx] at hh
      rw [hw]
      exact hh.2.2
    have hPack := high_collar_estimates hτ hm hH W.geometry.hw₀ hCP hI hBand
    have hEll : 1≤flux (corridorResidual d W.left W.right) W.a W.b :=
      hτ.trans (hH.trans hPack.vertical_le_flux)
    refine ⟨⟨b,?_,hI,⟨hEll,hPack.scale_comparison.2,?_,hPack.packing_input⟩⟩⟩
    · intro z hz
      have hh := hBand z hz
      have hh' := (le_max_left 2 (CP*W.w₀/τ)).trans hh.1
      exact ⟨hh.2,(by norm_num : (1:ℝ)≤2).trans hh'⟩
    · let ell := flux (corridorResidual d W.left W.right) W.a W.b
      have hI' := intervalIntegral.integral_mono_on_of_le_Ioo W.geometry.hab.le
        (continuous_const.intervalIntegrable W.a W.b : IntervalIntegrable (fun _ : ℝ => CP*W.w₀/τ) volume W.a W.b)
        hI.abs (fun z hz => (le_max_right 2 (CP*W.w₀/τ)).trans (hBand z hz).1)
      have h₁ : (CP*W.w₀/τ)*(W.b-W.a)≤ell := by
        simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm,ell,flux] using hI'
      have h₂ : 2*W.w₀≤ell := by
        calc
          _ ≤ CP*W.w₀ := mul_le_mul_of_nonneg_right hCP W.geometry.hw₀
          _ = (CP*W.w₀/τ)*τ := by field_simp
          _ ≤ (CP*W.w₀/τ)*(W.b-W.a) := mul_le_mul_of_nonneg_left hH
            (div_nonneg (mul_nonneg (by linarith) W.geometry.hw₀) hτ₀)
          _ ≤ ell := h₁
      exact h₂.trans (le_max_right _ _)

theorem signed_band_scale_and_count {ι : Type} [DecidableEq ι]
    {C E : Set Plane} {d : Plane → ℝ} {ws c CP τ T P Λ m : ℝ}
    {labels piece : Finset ι} {rep : ι → Plane} {orig : ι → AffineMatrix}
    {ratePow rPow aPow fPow packPow : ℕ} (hP : 2≤P)
    (model : BandModelNeighborhoods labels rep orig E d P rPow aPow fPow)
    (packing : OriginalPacking labels orig Λ packPow)
    (W : ActualBandedCorridor C E d ws c CP τ T (P^ratePow)) (J : SignedCorridorData W m)
    (hm : 1≤m) (hp : piece⊆labels) (hrep : ∀ i∈piece,rep i∈C) :
    let ell := flux (transverseResidual (corridorMid W.left W.right) d) W.a W.b
    let L := roundedDyadicScale (max m ell)
    let R := roundedDyadicScale m
    (piece.card : ℝ)≤P^(fPow*packPow+max rPow aPow+ratePow+9)*Λ*(L*R) ∧
      ∀ i∈piece,(rep i).2∈Ioo W.a W.b ∧
        |corridorMid W.left W.right (rep i).2-(rep i).1|≤L ∧
        |d (corridorMid W.left W.right (rep i).2,(rep i).2)-d (rep i)|≤P^ratePow*L ∧
        IntrinsicReach E d (rep i) (corridorMid W.left W.right (rep i).2,(rep i).2) (3*L) := by
  dsimp only
  let ell := flux (transverseResidual (corridorMid W.left W.right) d) W.a W.b
  let L := roundedDyadicScale (max m ell)
  let R := roundedDyadicScale m
  let k := fPow*packPow+max rPow aPow+ratePow+6
  have hP₁ : 1≤P := by linarith
  have hP₀ : 0≤P := by linarith
  have hF : 1≤ell := J.long.1
  have hE : ell≤L := (le_max_right _ _).trans (le_roundedDyadicScale _)
  have hR : m≤R := le_roundedDyadicScale _
  have hL₀ : 0≤L := zero_le_one.trans (one_le_roundedDyadicScale _)
  have hR₀ : 0≤R := zero_le_one.trans (one_le_roundedDyadicScale _)
  have hLR : m*ell≤L*R := by
    rw [mul_comm m ell]
    exact mul_le_mul hE hR (by linarith) (by linarith)
  have h₈ : (5:ℝ)≤P^3 := (show (5:ℝ)≤2^3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hP _)
  have hCount := actual_corridor_original_index_count hP model packing W hp hrep
  refine ⟨?_,fun i hi => actual_corridor_label_bridge W hP₁ (one_le_roundedDyadicScale _) (hrep i hi)
    (J.long.2.2.1.trans (le_roundedDyadicScale _))⟩
  calc
    _ ≤ P^k*Λ*(5*m*ell) := hCount.trans (mul_le_mul_of_nonneg_left J.long.2.2.2
      (mul_nonneg (pow_nonneg hP₀ _) packing.nonnegative))
    _ = 5*P^k*Λ*(m*ell) := by ring
    _ ≤ P^3*P^k*Λ*(L*R) := mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₈ (pow_nonneg hP₀ _)) packing.nonnegative) hLR
      (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg (mul_nonneg (pow_nonneg hP₀ _) (pow_nonneg hP₀ _)) packing.nonnegative)
    _ = _ := by
      have he : fPow*packPow+max rPow aPow+ratePow+9 = 3+k := by dsimp [k]; omega
      change P^3*P^k*Λ*(L*R) = P^(fPow*packPow+max rPow aPow+ratePow+9)*Λ*(L*R)
      rw [he,pow_add P 3 k]

end

end PaperI.CommonNullAssignment
