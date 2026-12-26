import RetainScale
import PaperILean.PlanarShrinkingLemma

/-! S451–469, S694–699. Apply the previously checked planar estimates to
the same physical cutoffs used for the identity. The derivative maximum
and both constants are fixed before the phase and the cutoff family. -/
noncomputable section
open PaperI PaperI.PlanarRegularized PaperI.PlanarReconstruction
open scoped Classical Matrix Matrix.L2OpNorm
namespace PaperI.PlanarPacket.Retained

theorem carrier_in_scaled_disk (x : Plane) (ρ : ℝ) (B : BinaryQuad) :
    carrier x ρ B ⊆ AllDim.affinePoint x (ρ • B) '' {u | coordinateL2Norm u ≤ 1} := by
  rintro _ ⟨u,hu,rfl⟩
  refine ⟨u, (show coordinateL2Norm u < 1 from hu).le, ?_⟩
  funext i
  simp only [AllDim.affinePoint,physicalMap,Pi.add_apply,Pi.smul_apply,Matrix.smul_apply,
    smul_eq_mul, Matrix.mulVec,dotProduct, Finset.mul_sum, mul_assoc]

theorem actual_linear (ξ : Fin 9 → ℝ) (x : Plane) (B : BinaryQuad) :
    PlanarShrinking.jetLinear (lowerRawToOrdinary ξ) x B =
      (planarRawBinaryJetCoordinates ξ x B).1 := by
  rw [← jet_linear]
  funext i
  exact (retainedLinearJet_actual_derivative ξ x B i).symm

def active_data {J : Type} [Fintype J] (ξ : Fin 9 → ℝ) (C₀ ρ : ℝ) (N : ℕ → ℝ)
    (x : J → Plane) (B : J → Frame) (ψ : J → Plane → ℝ) (a b : J → ℝ) :=
  SourceCutoffClauses x B ρ ψ N ∧
    ∀ j ∈ activeCutoffs ψ, SourceActiveClauses (lowerRawToOrdinary ξ) (x j)
      (B j).val (a j) (b j) C₀

theorem parent_zero (f : Plane → ℂ) (ξ : Fin 9 → ℝ) :
    planarRawParentIntegral f 0 ξ = 0 := by
  simp [planarRawParentIntegral,planarRawAmplitudeIntegral]

theorem actual_tail (f : Plane → ℂ) (hf : AllDim.SmoothCompactAmplitude f) (C₀ : ℝ)
    (D : ℕ → ℝ) (hD : ∀ n, 0 < D n) (n : ℕ) :
    ∃ C H : ℝ, 0 < C ∧ 0 < H ∧
    ∀ {J : Type} [Fintype J] (ξ : Fin 9 → ℝ) (ρ K L : ℝ)
      (x : J → Plane) (B : J → Frame) (ψ : J → Plane → ℝ) (a b : J → ℝ),
      0 < ρ → ρ ≤ 1 → 0 < K → 1 ≤ L → (∀ j, ‖(B j).val‖ ≤ 1) →
      active_data ξ C₀ ρ D x B ψ a b →
      (∑ j, if L*K < coordinateL2Norm (planarRawBinaryJetCoordinates ξ (x j) (B j).val).1
        then ‖planarRawParentIntegral f (ψ j) ξ‖ else 0) ≤ C * ((ρ*K)⁻¹)^n ∧
      ∀ j, ‖planarRawParentIntegral f (ψ j) ξ‖ ≤ H*(ρ^2*(B j).val.det) := by
  obtain ⟨A,hA,hc⟩ := PlanarShrinking.planar_raw_carrier_tail n C₀ f hf
  obtain ⟨Z,hZ,hp⟩ := PlanarShrinking.planar_raw_parent_shrinking 0 C₀ f hf
  let P := ∑ k ∈ Finset.range (n+3), D k
  have hP : ∀ k ≤ n+2, D k ≤ P := by
    intro k hk
    exact Finset.single_le_sum (fun i _ => (hD i).le)
      (show k ∈ Finset.range (n+3) from Finset.mem_range.mpr (by omega))
  have hP₀ : 0 < P := (hD 0).trans_le (hP 0 (by omega))
  let V := max 1 planarPackingVolumeBound
  have hv : 0 < V := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨A*P*V,Z*P,by positivity,by positivity,?_⟩
  intro J _ ξ ρ K L x B ψ a b hρ hρ' hK hL hB h
  obtain ⟨⟨_,hs,hu,_,hd,_,hm⟩,hj⟩ := h
  have hjet (j : J) (hne : ψ j ≠ 0) :
      planarTensorHSNorm (planarAffineJetTensor (lowerRawToOrdinary ξ) (x j) (B j).val 2)+
      planarTensorHSNorm (planarAffineJetTensor (lowerRawToOrdinary ξ) (x j) (B j).val 3) ≤ C₀ := by
    have h := (hj j ((mem_activeCutoffs _ _).mpr hne)).1
    rw [quadraticMatrix_HSNorm] at h
    exact h
  constructor
  · have h := hc Finset.univ ξ ψ x (fun j => (B j).val) ρ P V K L hρ hρ' hP₀.le hK hL
      (fun j _ => ⟨(B j).property,hB j⟩) (fun j _ => hs j)
      (fun j _ => (hu j).trans (carrier_in_scaled_disk _ _ _))
      (fun j _ z k hk => (hd j k z).trans (hP k hk)) (fun j _ => hjet j)
      (hm.trans (le_max_right _ _))
    simp only [Finset.sum_filter,actual_linear,div_eq_mul_inv,inv_pow] at h ⊢
    exact h
  · intro j
    by_cases hne : ψ j = 0
    · rw [hne,parent_zero,norm_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (B j).property.le)
    have h := hp ξ (ψ j) (x j) (B j).val ρ P (B j).property (hB j)
      hρ hρ' hP₀.le (hs j) ((hu j).trans (carrier_in_scaled_disk _ _ _))
      (fun z k hk => (hd j k z).trans (hP k (by omega))) (hjet j hne)
    simpa only [pow_zero,div_one] using h

#print axioms carrier_in_scaled_disk
#print axioms actual_linear
#print axioms parent_zero
#print axioms actual_tail
end PaperI.PlanarPacket.Retained
