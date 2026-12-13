import PaperILean.CommonNullBandReadout
import PaperILean.ModerateCorridorWhole

/-! The actual wide low and intermediate residual bands satisfy the source
conditions of the entire moderate ribbon theorem. -/

namespace PaperI.CommonNullAssignment

open Set FirstOrder
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ModerateCorridor PaperI.ShortProjectionCaps
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

theorem moderate_data_of_actual_band {C E A : Set Plane} {d : Plane → ℝ}
    {P τ ws c CP T cR : ℝ} {scalePow ratePow widthPow n : ℕ} {idx : ResidualIndex}
    (W : ActualBandedCorridor C E d ws c CP τ T (P^ratePow))
    (hidx : W.index = .large n idx) (hn : ∀ p, idx ≠ .high p)
    (hP : 2≤P) (hτ : 1≤τ) (hH : τ≤W.b-W.a) (hws : 0<ws)
    (hc : 0<c) (hc₁ : c≤1/4)
    (hScale : P^scalePow≤τ) (hWscale : τ/ws ≤ P^scalePow) (hCP : CP/2≤P^scalePow)
    (hcR : 0<cR) (hcR₁ : cR≤1/4) (hcRInv : cR⁻¹≤P^widthPow)
    (hCore : C ⊆ A) (hBuf : ∀ p∈closure A, HasACBuffer E d p 1)
    (hBound : ∀ p∈A, |p.1|+|p.2|+|d p|≤T)
    (hDiff : ∀ p∈C, DifferentiableAt ℝ d p)
    (hUR : ∀ p∈C, |uRate d p|≤P^ratePow) (hVR : ∀ p∈C, |vRate d p|≤P^ratePow) :
    CellData P τ W.a W.b W.w₀ (residualHigh CP W.w₀ τ/2) cR T scalePow ratePow widthPow W.left W.right A E d := by
  have hτ₀ : 0 < τ := by linarith
  have hPow : 1≤P^scalePow := one_le_pow₀ (by linarith)
  have hPos : 0<P^scalePow := by linarith
  have hGeo := W.geometry
  have hEq : W.w₀ = ws*2^n := by rw [W.width_scale,hidx]
  have hWidth (z : ℝ) (hz : z∈Ioo W.a W.b) :
      ws≤W.w₀ ∧ W.w₀≤corridorWidth W.left W.right z ∧ corridorWidth W.left W.right z≤2*W.w₀ := by
    have hB := W.exact_band z hz
    rw [hidx] at hB
    have hh := widthResidual_band_endpoints hws.le hB
    rw [hEq]
    exact hh
  obtain ⟨x,hx⟩ := nonempty_Ioo.mpr hGeo.hab
  have hwsW : ws≤W.w₀ := (hWidth x hx).1
  have hwT : W.w₀ ≤ T := by
    apply (hWidth x hx).2.1.trans
    obtain ⟨hl,hr⟩ := hGeo.sides_bound x (Ioo_subset_Icc_self hx)
    unfold corridorWidth
    linarith only [(abs_le.mp hl).1,(abs_le.mp hr).2]
  have hres (z : ℝ) (hz : z∈Ioo W.a W.b) :
      largeResidual (residualLow c W.w₀ T) (residualHigh CP W.w₀ τ)
        (corridorResidual d W.left W.right z) idx := by
    have hh := W.exact_band z hz
    rw [hidx] at hh
    rw [hEq]
    exact hh.2.2
  have ⟨_,hResidue,hα⟩ := large_nonhigh_residual hτ₀ hws hwsW hc.le hc₁ hGeo.hT hwT idx hn hres
  have hRupper : residualHigh CP W.w₀ τ / 2 ≤ P^scalePow*W.w₀/τ :=
    hResidue.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (max_le hWscale hCP) hGeo.hw₀) hτ₀.le)
  have hLoW : τ/P^scalePow ≤ W.w₀ := by
    have h := (div_le_iff₀ hws).mp hWscale
    exact (div_le_iff₀ hPos).mpr (h.trans ((mul_le_mul_of_nonneg_left hwsW hPos.le).trans_eq (mul_comm ..)))
  have hLoH : τ/P^scalePow ≤ W.b-W.a := (div_le_self (show 0≤τ by linarith) hPow).trans hH
  have hAC : graphCorridor W.a W.b W.left W.right ⊆ A := W.represented ▸ hCore
  refine ⟨hP,hScale,hLoW,hLoH,hRupper,hcR,hcR₁,hcRInv,hGeo.hT,hAC,hBuf,
    hGeo.left_cont.mono Ioo_subset_Icc_self,hGeo.right_cont.mono Ioo_subset_Icc_self,
    fun z hz => (hWidth z hz).2,fun p hp => hBound p (hAC hp),hGeo.field_cont,
    ?_,?_,?_,?_,hα⟩
  · exact W.represented ▸ hDiff
  · exact W.represented ▸ hUR
  · exact W.represented ▸ hVR
  · intro z hz
    exact (((hGeo.left_deriv z hz).add (hGeo.right_deriv z hz)).div_const 2).differentiableAt

end

end PaperI.CommonNullAssignment
