import PaperILean.Nov18CollarGraphRanges
import PaperILean.Nov18CollarRaw

noncomputable section
namespace PaperI.CollarGraph
open MvPolynomial Matrix StrongAtlas CollarNet CollarVolume NullSlice Filter ParentLift VerticalRibbon
open BinaryExternalJetTransport
open StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
private abbrev Tangent := BinaryExternalJetTransport.Tangent
open scoped ContDiff Matrix Topology

private theorem graph_germ {c d : Tangent → ℝ} {ψ : Tangent → Tangent}
    (he : c =ᶠ[𝓝 (0:Tangent)] d) (hψ : ContinuousAt ψ 0) (h0 : ψ 0 = 0)
    {w : Bool} {D : ℕ} (s : GraphRows w D) :
    graphTaylorReadout (c ∘ ψ) s = graphTaylorReadout (d ∘ ψ) s := by
  apply spatialTaylorCoeff_eq_of_germ
  exact he.comp_tendsto (by simpa only [h0] using hψ.tendsto)

open private PaperI.NullSlice.matrixLinear_tangential from PaperILean.NullSliceNativeDet in
theorem restored_native_bound {I : Type} [Fintype I] {D : ℕ} (hD : 6≤D) (j : GraphRows false D ↪ I)
    {S : Seed} (hs : S.Smooth 2) (hs1 : S.Smooth 1) (h0 : S.Centered) (hdet : S.jac 0≠0)
    (Y : I → ℝ) (c : Tangent → ℝ) (hc : ContDiffAt ℝ 2 c 0)
    (hY : ∀ a, Y (j a)=graphTaylorReadout (c ∘ tangentMap S) a)
    {B : ℝ} (hPhys : ∀ a : FullIndex 2, |spatialJet 2 c a|≤B)
    (hNative : ∀ i l, i+l≤2*D → |spatialTaylorCoeff i l (c ∘ tangentMap S)|≤B) (s : GraphRows false D) :
    |restoreQuadratic hD false j (tangentMap S) Y (j s)|≤B := by
  let e := (quadraticSlots hD false).trans j
  by_cases hh : j s∈Set.range e
  · obtain ⟨a,ha⟩ := hh
    have hJ : (tangentialMatrix (collarMatrix S)).det ≠ 0 := by rwa [collarMatrix_det hs1]
    have hd : HasFDerivAt (tangentMap S) (matrixLinear (tangentialMatrix (collarMatrix S))) 0 := by
      rw [PaperI.NullSlice.matrixLinear_tangential]
      exact tangentMap_derivative hs1
    rw [← ha]
    exact (restoreQuadratic_read hD false j (tangentMap_smooth hs) (tangentMap_center h0) _ hd hJ c hc Y hY a) ▸ hPhys a
  · rw [restoreQuadratic_other hD false j _ Y _ hh,hY]
    exact hNative _ _ (selectedRow_tangent_order_le D hD false s.val)

private theorem physical_two_le {D : ℕ} (hD : 6≤D) (A : FullIndex 2 → ℝ) (hA : ∀ a,1≤A a)
    {H : ℝ} (hH : 1≤H) {c : Tangent → ℝ}
    (h : ∀ a, |spatialJet 2 c a|≤A a*H^(2*(fullExponent a 0+fullExponent a 1))) (a : FullIndex 2) :
    |spatialJet 2 c a|≤(∑ b,A b)*H^(6*D) := by
  exact (h a).trans (mul_le_mul (Finset.single_le_sum (fun b _ => zero_le_one.trans (hA b)) (Finset.mem_univ a))
    (pow_le_pow_right₀ hH (by have hx := fullExponent_order a; omega)) (by positivity)
    (Finset.sum_nonneg fun b _ => zero_le_one.trans (hA b)))

/-- All graph slots of the actual base output after physical quadratic restoration,
on the same rounded tag and the actual normalized root. -/
theorem base_restored_graph_intervals {k : ℕ} (hD : 6≤k) :
    ∃ C : ℝ, 1≤C ∧ ∀ (u : SeedIndex k → ℝ) {H : ℝ}, 1≤H → (∀ s, |u s|≤H) →
      (seedFromCoeffs k u).jac 0≠0 →
      ∀ (F : CoefficientSpace k), coefficientEuclideanNorm F≤H →
      originalNormalPhase F 2 0≠0 → |(originalNormalPhase F 2 0)⁻¹|≤H →
      ∀ c : Tangent → ℝ, c 0=0 → HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0 →
      (∀ᶠ v in 𝓝 (0:Tangent), originalNormalPhase F 1 ![c v,v 0,v 1] = 0) →
      let S := seedFromCoeffs k u
      let j := baseVerticalGraphSlots false k hD
      ∀ s, |restoreQuadratic hD false j (tangentMap S) (baseRaw k hD S F) (j s)|≤ C*H^(6*k) := by
  classical
  obtain ⟨B,hB,hNative⟩ := base_native_graph_bound k
  choose A hA ha using fun a : FullIndex 2 => baseParent_originalGraph_rowBound k
    (fullExponent a 0) (fullExponent a 1) ((fullExponent_order a).trans (by omega))
  let K := max 1 (max B (∑ a,A a))
  refine ⟨K,le_max_left _ _,?_⟩
  intro u H hH hu hJ F hF hp hi c hc h1 hr S j s
  have hS := seedFromCoeffs_smooth k u
  have hSc := seedFromCoeffs_centered k u
  have hψ := tangentMap_smooth (hS 2)
  have hψ0 := tangentMap_center hSc
  have hN := (centeredBaseParentGraph F c hc h1.continuousAt hr hp).2.2.2
  have hp' : originalNormalPhase F (1+1) ![c 0,(0:Tangent) 0,(0:Tangent) 1]≠0 := by
    rwa [hc,physical_origin_vector]
  have hs := (originalNormalPhase_same_graph_smooth F 1 c 0 h1.continuousAt hr hp').of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  apply restored_native_bound hD j (hS 2) (hS 1) hSc hJ _ c hs _ _ _ s
  · intro a
    exact (baseAtlas_vertical_graph_slots hD false _ F a).trans (graph_germ hN hψ.continuousAt hψ0 a)
  · intro a
    exact (physical_two_le hD A hA hH (fun a => ha a H hH F hF hp hi c hc h1 hr) a).trans
      (mul_le_mul_of_nonneg_right ((le_max_right B _).trans (le_max_right 1 _)) (by positivity))
  · intro i l hh
    exact (hNative u hH hu F hF hp hi c hc h1 hr i l hh).trans
      (mul_le_mul_of_nonneg_right ((le_max_left B _).trans (le_max_right 1 _)) (by positivity))

/-- The lifted statement reads the full parent output after restoring the same six
coordinates and includes every retained curved graph row in its fixed tag. -/
theorem lifted_restored_graph_intervals {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r) :
    ∃ C : ℝ, 1≤C ∧ ∀ (u : SeedIndex k → ℝ) {H : ℝ}, 1≤H → (∀ s, |u s|≤H) →
      (seedFromCoeffs k u).jac 0≠0 →
      ∀ (F : CoefficientSpace k), coefficientEuclideanNorm F≤H →
      originalNormalPhase F (r+2) 0≠0 → |(originalNormalPhase F (r+2) 0)⁻¹|≤H →
      ∀ c : Tangent → ℝ, c 0=0 → HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0 →
      (∀ᶠ v in 𝓝 (0:Tangent), originalNormalPhase F (r+1) ![c v,v 0,v 1] = 0) →
      let S := seedFromCoeffs k u
      let j := liftedVerticalGraphSlots false k r hr hrk hD
      ∀ s, |restoreQuadratic hD false j (tangentMap S) (liftedRaw k r hr hrk hD S F) (j s)|≤ C*H^(6*(k-r)) := by
  classical
  obtain ⟨B,hB,hNative⟩ := lifted_native_graph_bound k r hr hrk
  choose A hA ha using fun a : FullIndex 2 => liftedParent_originalGraph_rowBound hr hrk
    (fullExponent a 0) (fullExponent a 1) ((fullExponent_order a).trans (by omega))
  let K := max 1 (max B (∑ a,A a))
  refine ⟨K,le_max_left _ _,?_⟩
  intro u H hH hu hJ F hF hp hi c hc h1 hroot S j s
  have hS := seedFromCoeffs_smooth k u
  have hSc := seedFromCoeffs_centered k u
  have hψ := tangentMap_smooth (hS 2)
  have hψ0 := tangentMap_center hSc
  have hN := (centeredLiftedParentGraph hr hrk F c hc h1.continuousAt hroot hp).2.2.2
  have hp' : originalNormalPhase F (r+1+1) ![c 0,(0:Tangent) 0,(0:Tangent) 1]≠0 := by
    rwa [hc,physical_origin_vector]
  have hs := (originalNormalPhase_same_graph_smooth F (r+1) c 0 h1.continuousAt hroot hp').of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  apply restored_native_bound hD j (hS 2) (hS 1) hSc hJ _ c hs _ _ _ s
  · intro a
    exact (liftedAtlas_vertical_graph_slots hr hrk hD false _ F a).trans (graph_germ hN hψ.continuousAt hψ0 a)
  · intro a
    exact (physical_two_le hD A hA hH (fun a => ha a H hH F hF hp hi c hc h1 hroot) a).trans
      (mul_le_mul_of_nonneg_right ((le_max_right B _).trans (le_max_right 1 _)) (by positivity))
  · intro i l hh
    exact (hNative u hH hu F hF hp hi c hc h1 hroot i l hh).trans
      (mul_le_mul_of_nonneg_right ((le_max_left B _).trans (le_max_right 1 _)) (by positivity))

end PaperI.CollarGraph
