import PacketOwners
import PacketPhysicalTail

/-! S143–145, S720. The zeroth cutoff bound on the normalized carrier
suffices at every raw frequency, even away from the containing window.
No active-jet estimate is needed for this step. -/
noncomputable section
open PaperI PaperI.PlanarReconstruction MeasureTheory Set
open scoped Classical ENNReal
namespace PaperI.PlanarPacket.Retained

def packetConstant (A : ℝ) (D : ℕ → ℝ) := A * D 0 * (volume unitBall).toReal

private theorem disk_finite : volume unitBall < ⊤ := by
  have hsubset : unitBall ⊆ Icc (fun _ => (-1 : ℝ)) (fun _ => 1) := by
    intro z hz
    have hz' : eNorm z < 1 := hz
    have hcoord (i : Fin 2) : |z i| ≤ 1 := (eNorm_component z i).trans hz'.le
    exact ⟨fun i => (abs_le.mp (hcoord i)).1, fun i => (abs_le.mp (hcoord i)).2⟩
  exact (measure_mono hsubset).trans_lt isCompact_Icc.measure_lt_top

theorem raw_parent_size {J : Type} [Fintype J] {ρ A : ℝ} {D : ℕ → ℝ}
    {x : J → Plane} {B : J → Frame} {ψ : J → Plane → ℝ}
    (h : SourceCutoffClauses x B ρ ψ D) (a : Plane → ℂ)
    (ha : ∀ u, ‖a u‖ ≤ A) (j : J) (ξ : Fin 9 → ℝ) :
    ‖planarRawParentIntegral a (ψ j) ξ‖ ≤ packetConstant A D * (ρ^2 * (B j).val.det) := by
  let E := carrier (x j) ρ (B j).val
  let F := fun u : Plane => a u * (ψ j u : ℂ) * cubicE2pi (lowerRawPhase ξ u)
  have hE : volume E < ⊤ := by
    unfold E
    rw [carrier_volume]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top disk_finite
  have hz (u) (hu : u ∉ E) : F u = 0 := by
    have h0 := image_eq_zero_of_nmem_tsupport
      (show u ∉ tsupport (ψ j) from fun h' => hu (h.2.2.1 j h'))
    simp [F,h0]
  have hf (u) (hu : u ∈ E) : ‖F u‖ ≤ A * D 0 := by
    have hp : ‖ψ j u‖ ≤ D 0 := by
      obtain ⟨z,_,rfl⟩ := hu
      simpa only [norm_iteratedFDeriv_zero] using h.2.2.2.2.1 j 0 z
    have he : ‖cubicE2pi (lowerRawPhase ξ u)‖ = 1 := by
      simp [cubicE2pi, Complex.norm_exp, Complex.mul_re]
    unfold F
    rw [norm_mul, he, mul_one, norm_mul, Complex.norm_real]
    exact mul_le_mul (ha u) hp (norm_nonneg _) ((norm_nonneg _).trans (ha u))
  have hb := norm_setIntegral_le_of_norm_le_const hE hf
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz, Measure.real, show E = carrier (x j) ρ (B j).val from rfl,
    carrier_volume, sq_abs, ENNReal.toReal_ofReal_mul _ _
      (mul_nonneg (sq_nonneg _) (B j).property.le)] at hb
  exact hb.trans_eq (by unfold packetConstant; ring)

theorem packet_trivial {J : Type} [Fintype J] {ρ A : ℝ} {D : ℕ → ℝ}
    {x : J → Plane} {B : J → Frame} {ψ : J → Plane → ℝ}
    (h : SourceCutoffClauses x B ρ ψ D) (a : Plane → ℂ)
    (ha : ∀ u, ‖a u‖ ≤ A) (hD : 0 ≤ D 0) (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (j : J) (ξ : Fin 9 → ℝ) (w : ℝ) (k : Label) :
    ‖packetValue w k (x j) (B j).val ξ (planarRawParentIntegral a (ψ j) ξ)‖ ≤
      packetConstant A D * (ρ^2 * (B j).val.det) ∧
    packetConstant A D * (ρ^2 * (B j).val.det) ≤ packetConstant A D * (B j).val.det := by
  have hA : 0 ≤ A := (norm_nonneg _).trans (ha 0)
  refine ⟨(norm_packetValue_le ..).trans (raw_parent_size h a ha j ξ),?_⟩
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (B j).property.le (pow_le_one₀ hρ.le hρ'))
    (mul_nonneg (mul_nonneg hA hD) ENNReal.toReal_nonneg)

#print axioms raw_parent_size
#print axioms packet_trivial
end PaperI.PlanarPacket.Retained
