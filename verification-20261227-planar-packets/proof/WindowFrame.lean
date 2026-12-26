import PacketBound
import PaperILean.PlanarReconstructionCatalogueSpec

/-! Supplement S595–641. Change the angular lift to the normalized parameter.
The physical bound is taken after rotation, in the coordinate maximum norm. -/
open Matrix Set
open PaperI.PlanarReconstruction
noncomputable section
namespace PaperI.PlanarPacket.Projected

def actualFrame (δ τ θ : ℝ) : BinaryQuad :=
  planarWindowRotation θ * planarOrbitDiagonal δ τ

def actualCenter (δ τ θ ζ : ℝ) (m : Fin 2 → ℤ) : BinaryVec :=
  actualFrame δ τ θ *ᵥ mesh ζ m

theorem actual_jet (ξ : Fin 9 → ℝ) (δ τ θ ζ : ℝ) (m : Fin 2 → ℤ) (ht : 0 < τ) :
    jet ξ τ (planarOrbitDiagonal δ τ) (state τ (θ/τ) (mesh ζ m)) (θ/τ) =
      planarRawBinaryJetCoordinates ξ (actualCenter δ τ θ ζ m) (actualFrame δ τ θ) := by
  have h : τ * (θ / τ) = θ := mul_div_cancel₀ _ ht.ne'
  simp only [jet, planarRawOrbitMap, state, planar_packet_state_center δ τ (θ/τ) ht.ne',
    planarOrbitDiagonal_mul_normalized δ τ (θ/τ) ht.ne', h, actualCenter, actualFrame]

theorem actual_ranges {δ τ θ ζ B : ℝ} {m : Fin 2 → ℤ}
    (hb : ‖actualCenter δ τ θ ζ m‖ ≤ B) :
    |δ * (ζ * m 0)| ≤ 2*B ∧ |(δ/τ) * (ζ * m 1)| ≤ 2*B := by
  have H (v : Plane) : eNorm v ≤ 2 * ‖v‖ := by
    have hs (i : Fin 2) : v i ^ 2 ≤ ‖v‖ ^ 2 := by
      have hi : |v i| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg v)).mpr hi
    nlinarith [eNorm_sq v, eNorm_nonneg v, norm_nonneg v, hs 0, hs 1]
  have h := (H _).trans (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2))
  rw [actualCenter,actualFrame,← Matrix.mulVec_mulVec] at h
  change eNorm (rotation θ *ᵥ (planarOrbitDiagonal δ τ *ᵥ mesh ζ m)) ≤ _ at h
  rw [rotation_eNorm] at h
  constructor
  · simpa [planarOrbitDiagonal,mesh,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using
      (eNorm_component _ 0).trans h
  · simpa [planarOrbitDiagonal,mesh,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using
      (eNorm_component _ 1).trans h

theorem actual_period {θ τ : ℝ} (ht : 0 < τ) (h : θ ∈ Icc 0 (2*Real.pi)) :
    θ/τ ∈ Icc 0 (planarOrbitPeriod τ) :=
  ⟨div_nonneg h.1 ht.le,div_le_div_of_nonneg_right h.2 ht.le⟩

theorem actual_separation {θ θ' τ σ : ℝ} (ht : 0 < τ) (h : σ*τ ≤ |θ-θ'|) :
    σ ≤ |θ/τ-θ'/τ| := by
  rw [← sub_div, abs_div, abs_of_pos ht, le_div_iff₀ ht]
  exact h

theorem actual_eq {θ θ' τ : ℝ} (ht : 0 < τ) : θ/τ = θ'/τ ↔ θ = θ' :=
  div_left_inj' ht.ne'

#print axioms actual_jet
#print axioms actual_ranges
#print axioms actual_period
#print axioms actual_separation
#print axioms actual_eq
end PaperI.PlanarPacket.Projected
