import PaperILean.Nov18CollarNativeGraphOutput

noncomputable section
namespace PaperI.CollarGraph
open Filter Matrix NullSlice CollarVolume CollarNet ParentLift StrongAtlas
open StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity VerticalRibbon BinaryExternalJetTransport
open scoped Matrix Topology

private abbrev PlaneVector := BinaryExternalJetTransport.Tangent

private theorem fullExponent_inj (n : ℕ) : Function.Injective (@fullExponent n) := by
  intro a b h
  apply (DerivativeAtlasLayerIndex.fullNaturalIndexEquiv n).injective
  apply Subtype.ext
  funext i
  rw [DerivativeAtlasLayerIndex.fullNaturalIndexEquiv_exponent,
    DerivativeAtlasLayerIndex.fullNaturalIndexEquiv_exponent] at h
  exact congrArg (fun e : Fin 2 →₀ ℕ => e i) h

private def polyIndex (n i l : ℕ) (h : i+l≤n) : FullIndex n :=
  (DerivativeAtlasLayerIndex.fullNaturalIndexEquiv n).symm ⟨![i,l],by simpa [Fin.sum_univ_two] using h⟩

private theorem polyIndex_coords {n i l : ℕ} (h : i+l≤n) :
    fullExponent (polyIndex n i l h) 0=i ∧ fullExponent (polyIndex n i l h) 1=l := by
  rw [DerivativeAtlasLayerIndex.fullNaturalIndexEquiv_exponent]
  simp only [polyIndex,Equiv.apply_symm_apply]
  exact ⟨rfl,rfl⟩

/-- Exactly the whole lower triangle inside either actual graph window. -/
def lowerGraphSlots {D : ℕ} (hD : 6≤D) (w : Bool) : FullIndex (D-2) ↪ GraphRows w D where
  toFun a := ⟨⟨(1,fullExponent a 0,fullExponent a 1),Or.inr (Or.inr (Or.inl ⟨rfl,
    graphBound_of_total hD w (fullExponent_order a)⟩))⟩,rfl⟩
  inj' a b hab := by
    apply fullExponent_inj _
    have h := congrArg graphIndex hab
    change rowExponent (fullExponent a 0) (fullExponent a 1) =
      rowExponent (fullExponent b 0) (fullExponent b 1) at h
    rwa [rowExponent_expand,rowExponent_expand] at h

theorem lowerGraphSlots_range {D : ℕ} (hD : 6≤D) (w : Bool) (s : GraphRows w D) :
    s ∈ Set.range (lowerGraphSlots hD w) ↔ s.val.val.2.1+s.val.val.2.2≤D-2 := by
  constructor
  · rintro ⟨a,rfl⟩
    exact fullExponent_order a
  · intro h
    let a := polyIndex (D-2) s.val.val.2.1 s.val.val.2.2 h
    refine ⟨a,graphIndex_injective ?_⟩
    change rowExponent (fullExponent a 0) (fullExponent a 1) = rowExponent _ _
    rw [(polyIndex_coords h).1,(polyIndex_coords h).2]

def restoreLowerBlock {I : Type} [Fintype I] {D : ℕ} (hD : 6≤D) (w : Bool)
    (j : GraphRows w D ↪ I) (ψ : PlaneVector → PlaneVector) : (I → ℝ) →L[ℝ] (I → ℝ) :=
  changeGraphOutput ((lowerGraphSlots hD w).trans j) (fullJetMatrix (D-2) ψ)⁻¹

theorem restoreLowerBlock_det {I : Type} [Fintype I] {D : ℕ} (hD : 6≤D) (w : Bool)
    (j : GraphRows w D ↪ I) {ψ : PlaneVector → PlaneVector} (hs : ContDiffAt ℝ (D-2:ℕ) ψ 0)
    (h0 : ψ 0=0) (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : HasFDerivAt ψ (matrixLinear M) 0) :
    (restoreLowerBlock hD w j ψ).det=(M.det^(D.choose 3))⁻¹ := by
  rw [restoreLowerBlock,changeGraphOutput_det,Matrix.det_nonsing_inv,Ring.inverse_eq_inv,
    actual_full_binary_jet_determinant _ ψ hs h0 M hM,show D-2+2=D by omega]

open private PaperI.NullSlice.matrixLinear_tangential from PaperILean.NullSliceNativeDet in
theorem restoreLowerBlock_conditioned {I : Type} [Fintype I] {D : ℕ} (hD : 6≤D) (w : Bool)
    (j : GraphRows w D ↪ I) {S : Seed} (hs : S.Smooth (D-2)) (h0 : S.Centered)
    (hmin : 1/2≤S.jac 0) (hmax : S.jac 0≤3/2) :
    let T := restoreLowerBlock hD w j (tangentMap S)
    T.det=((S.jac 0)^(D.choose 3))⁻¹ ∧ (2/3:ℝ)^(D.choose 3)≤T.det ∧ T.det≤2^(D.choose 3) := by
  have h1 := Seed.smooth_lower hs (by omega : 1≤D-2)
  let M := tangentialMatrix (collarMatrix S)
  have hd : HasFDerivAt (tangentMap S) (matrixLinear M) 0 := by
    change HasFDerivAt _ (matrixLinear (tangentialMatrix (collarMatrix S))) _
    rw [PaperI.NullSlice.matrixLinear_tangential]
    exact tangentMap_derivative h1
  have hh := restoreLowerBlock_det hD w j (tangentMap_smooth hs) (tangentMap_center h0) M hd
  rw [show M.det=S.jac 0 from collarMatrix_det h1] at hh
  dsimp only
  refine ⟨hh,?_,?_⟩
  · rw [hh,← inv_pow]
    apply pow_le_pow_left₀ (by norm_num)
    have he := inv_anti₀ (by linarith : 0<S.jac 0) hmax
    norm_num at he ⊢
    linarith
  · rw [hh,← inv_pow]
    apply pow_le_pow_left₀ (inv_nonneg.mpr (by linarith))
    have he := inv_anti₀ (by norm_num : (0:ℝ)<1/2) hmin
    norm_num at he
    linarith

theorem restoreLowerBlock_read {I : Type} [Fintype I] {D : ℕ} (hD : 6≤D) (w : Bool)
    (j : GraphRows w D ↪ I) {ψ : PlaneVector → PlaneVector} (hs : ContDiffAt ℝ (D-2:ℕ) ψ 0)
    (h0 : ψ 0=0) (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : HasFDerivAt ψ (matrixLinear M) 0) (hd : M.det≠0)
    {c : PlaneVector → ℝ} (hc : ContDiffAt ℝ (D-2:ℕ) c 0) (Y : I → ℝ)
    (hY : ∀ s, Y (j s)=graphTaylorReadout (c ∘ ψ) s) (a : FullIndex (D-2)) :
    restoreLowerBlock hD w j ψ Y (j (lowerGraphSlots hD w a))=spatialJet (D-2) c a := by
  let e := (lowerGraphSlots hD w).trans j
  have he : (fun a => Y (e a))=spatialJet (D-2) (c ∘ ψ) := funext fun a => hY (lowerGraphSlots hD w a)
  have hk := actual_full_binary_jet_determinant (D-2) ψ hs h0 M hM
  change changeGraphOutput e _ Y (e a) = _
  rw [changeGraphOutput_readGraph,he,spatialJet_comp hc hs h0,Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hk ▸ pow_ne_zero _ hd)),Matrix.one_mulVec]

theorem restoreLowerBlock_out {I : Type} [Fintype I] {D : ℕ} (hD : 6≤D) (w : Bool)
    (j : GraphRows w D ↪ I) (ψ : PlaneVector → PlaneVector) (Y : I → ℝ)
    (i : I) (hi : i ∉ Set.range ((lowerGraphSlots hD w).trans j)) :
    restoreLowerBlock hD w j ψ Y i = Y i :=
  changeGraphOutput_readScalar _ _ Y ⟨i,hi⟩

theorem restoreLowerBlock_graph {I : Type} [Fintype I] {D : ℕ} (hD : 6≤D) (w : Bool)
    (j : GraphRows w D ↪ I) {ψ : PlaneVector → PlaneVector} (hs : ContDiffAt ℝ (D-2:ℕ) ψ 0)
    (h0 : ψ 0=0) (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : HasFDerivAt ψ (matrixLinear M) 0) (hd : M.det≠0)
    {c : PlaneVector → ℝ} (hc : ContDiffAt ℝ (D-2:ℕ) c 0) (Y : I → ℝ)
    (hY : ∀ s, Y (j s)=graphTaylorReadout (c ∘ ψ) s) (s : GraphRows w D) :
    restoreLowerBlock hD w j ψ Y (j s) =
      if s.val.val.2.1+s.val.val.2.2≤D-2 then graphTaylorReadout c s else graphTaylorReadout (c ∘ ψ) s := by
  split
  · rename_i hh
    obtain ⟨a,rfl⟩ := (lowerGraphSlots_range hD w s).mpr hh
    exact restoreLowerBlock_read hD w j hs h0 M hM hd hc Y hY a
  · rename_i hh
    rw [restoreLowerBlock_out]
    · exact hY s
    · rintro ⟨a,ha⟩
      exact hh ((lowerGraphSlots_range hD w s).mp ⟨a,j.injective ha⟩)

theorem restoreLowerBlock_four {k D : ℕ} (hD : 6≤D) (j : GraphRows false D ↪ MonomialIndex k)
    {ψ : PlaneVector → PlaneVector} (hs : ContDiffAt ℝ (D-2:ℕ) ψ 0) (h0 : ψ 0=0)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : HasFDerivAt ψ (matrixLinear M) 0) (hd : M.det≠0)
    (Γ : CoefficientSpace k × PlaneVector → ℝ) (F : CoefficientSpace k) (Y : CoefficientSpace k)
    (hc : ContDiffAt ℝ (D-2:ℕ) (fun v => Γ (F,v)) 0)
    (hY : ∀ s, Y (j s)=graphTaylorReadout ((fun v => Γ (F,v)) ∘ ψ) s) (i : Fin 4) :
    restoreLowerBlock hD false j ψ Y (j (widePhysicalGraphRow D hD i)) = fourGraphRows Γ F i := by
  have hp := fullExponent_order (nullQuadraticIndex i)
  rw [nullQuadraticIndex_exponent] at hp
  have hh : (widePhysicalGraphRow D hD i).val.val.2.1+(widePhysicalGraphRow D hD i).val.val.2.2≤D-2 :=
    hp.trans (by omega)
  rw [restoreLowerBlock_graph hD false j hs h0 M hM hd hc Y hY,if_pos hh]
  exact widePhysicalGraphRow_value hD Γ F i (hc.of_le (by exact_mod_cast (show 2≤D-2 by omega)))


open private PaperI.NullSlice.matrixLinear_tangential from PaperILean.NullSliceNativeDet in
private theorem lower_intervals_of_graph_bounds {I : Type} [Fintype I] {D : ℕ} (hD : 6≤D)
    (j : GraphRows false D ↪ I) {S : Seed} (hs : S.Smooth (D-2)) (h0 : S.Centered) (hJ : S.jac 0≠0)
    (Y : I → ℝ) (c : PlaneVector → ℝ) (hc : ContDiffAt ℝ (D-2:ℕ) c 0)
    (hY : ∀ s, Y (j s)=graphTaylorReadout (c ∘ tangentMap S) s) {B : ℝ}
    (hp : ∀ a : FullIndex (D-2), |spatialJet (D-2) c a|≤B)
    (hn : ∀ i l, i+l≤2*D → |spatialTaylorCoeff i l (c ∘ tangentMap S)|≤B) (s : GraphRows false D) :
    |restoreLowerBlock hD false j (tangentMap S) Y (j s)|≤B := by
  have hs1 := Seed.smooth_lower hs (by omega : 1≤D-2)
  let M := tangentialMatrix (collarMatrix S)
  have hm : HasFDerivAt (tangentMap S) (matrixLinear M) 0 := by
    change HasFDerivAt _ (matrixLinear (tangentialMatrix (collarMatrix S))) _
    rw [PaperI.NullSlice.matrixLinear_tangential]
    exact tangentMap_derivative hs1
  have hdet : M.det≠0 := (collarMatrix_det hs1) ▸ hJ
  rw [restoreLowerBlock_graph hD false j (tangentMap_smooth hs) (tangentMap_center h0) M hm hdet hc Y hY s]
  split
  · rename_i h
    obtain ⟨a,rfl⟩ := (lowerGraphSlots_range hD false s).mpr h
    exact hp a
  · exact hn _ _ (selectedRow_tangent_order_le D hD false s.val)

private theorem lower_physical_le {D : ℕ} (A : FullIndex (D-2) → ℝ) (hA : ∀ a,1≤A a)
    {H : ℝ} (hH : 1≤H) {c : PlaneVector → ℝ}
    (h : ∀ a, |spatialJet (D-2) c a|≤A a*H^(2*(fullExponent a 0+fullExponent a 1))) (a : FullIndex (D-2)) :
    |spatialJet (D-2) c a|≤(∑ b,A b)*H^(6*D) := by
  exact (h a).trans (mul_le_mul (Finset.single_le_sum (fun b _ => zero_le_one.trans (hA b)) (Finset.mem_univ a))
    (pow_le_pow_right₀ hH (by have hx := fullExponent_order a; omega)) (by positivity)
    (Finset.sum_nonneg fun b _ => zero_le_one.trans (hA b)))

open private PaperI.CollarGraph.graph_germ from PaperILean.Nov18CollarNativeGraphOutput in
/-- All graph slots of the actual base output after physical lower-triangle restoration,
on the same rounded tag and the actual normalized root. -/
theorem base_lower_graph_intervals {k : ℕ} (hD : 6≤k) :
    ∃ C : ℝ, 1≤C ∧ ∀ (u : SeedIndex k → ℝ) {H : ℝ}, 1≤H → (∀ s, |u s|≤H) →
      (seedFromCoeffs k u).jac 0≠0 →
      ∀ (F : CoefficientSpace k), coefficientEuclideanNorm F≤H →
      originalNormalPhase F 2 0≠0 → |(originalNormalPhase F 2 0)⁻¹|≤H →
      ∀ c : PlaneVector → ℝ, c 0=0 → HasFDerivAt c (0 : PlaneVector →L[ℝ] ℝ) 0 →
      (∀ᶠ v in 𝓝 (0:PlaneVector), originalNormalPhase F 1 ![c v,v 0,v 1] = 0) →
      let S := seedFromCoeffs k u
      let j := baseVerticalGraphSlots false k hD
      ∀ s, |restoreLowerBlock hD false j (tangentMap S) (baseRaw k hD S F) (j s)|≤ C*H^(6*k) := by
  classical
  obtain ⟨B,hB,hNative⟩ := base_native_graph_bound k
  choose A hA ha using fun a : FullIndex (k-2) => baseParent_originalGraph_rowBound k
    (fullExponent a 0) (fullExponent a 1) ((fullExponent_order a).trans (by omega))
  let K := max 1 (max B (∑ a,A a))
  refine ⟨K,le_max_left _ _,?_⟩
  intro u H hH hu hJ F hF hp hi c hc h1 hr S j s
  have hS := seedFromCoeffs_smooth k u
  have hSc := seedFromCoeffs_centered k u
  have hψ := tangentMap_smooth (hS 2)
  have hψ0 := tangentMap_center hSc
  have hN := (centeredBaseParentGraph F c hc h1.continuousAt hr hp).2.2.2
  have hp' : originalNormalPhase F (1+1) ![c 0,(0:PlaneVector) 0,(0:PlaneVector) 1]≠0 := by
    rwa [hc,physical_origin_vector]
  have hs := (originalNormalPhase_same_graph_smooth F 1 c 0 h1.continuousAt hr hp').of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl (k-2))
  apply lower_intervals_of_graph_bounds hD j (hS (k-2)) hSc hJ _ c hs _ _ _ s
  · intro a
    exact (baseAtlas_vertical_graph_slots hD false _ F a).trans (PaperI.CollarGraph.graph_germ hN hψ.continuousAt hψ0 a)
  · intro a
    exact (lower_physical_le A hA hH (fun a => ha a H hH F hF hp hi c hc h1 hr) a).trans
      (mul_le_mul_of_nonneg_right ((le_max_right B _).trans (le_max_right 1 _)) (by positivity))
  · intro i l hh
    exact (hNative u hH hu F hF hp hi c hc h1 hr i l hh).trans
      (mul_le_mul_of_nonneg_right ((le_max_left B _).trans (le_max_right 1 _)) (by positivity))

open private PaperI.CollarGraph.graph_germ from PaperILean.Nov18CollarNativeGraphOutput in
/-- The lifted statement reads the full parent output after restoring the full lower
triangle and includes every retained curved graph row in its fixed tag. -/
theorem lifted_lower_graph_intervals {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r) :
    ∃ C : ℝ, 1≤C ∧ ∀ (u : SeedIndex k → ℝ) {H : ℝ}, 1≤H → (∀ s, |u s|≤H) →
      (seedFromCoeffs k u).jac 0≠0 →
      ∀ (F : CoefficientSpace k), coefficientEuclideanNorm F≤H →
      originalNormalPhase F (r+2) 0≠0 → |(originalNormalPhase F (r+2) 0)⁻¹|≤H →
      ∀ c : PlaneVector → ℝ, c 0=0 → HasFDerivAt c (0 : PlaneVector →L[ℝ] ℝ) 0 →
      (∀ᶠ v in 𝓝 (0:PlaneVector), originalNormalPhase F (r+1) ![c v,v 0,v 1] = 0) →
      let S := seedFromCoeffs k u
      let j := liftedVerticalGraphSlots false k r hr hrk hD
      ∀ s, |restoreLowerBlock hD false j (tangentMap S) (liftedRaw k r hr hrk hD S F) (j s)|≤ C*H^(6*(k-r)) := by
  classical
  obtain ⟨B,hB,hNative⟩ := lifted_native_graph_bound k r hr hrk
  choose A hA ha using fun a : FullIndex (k-r-2) => liftedParent_originalGraph_rowBound hr hrk
    (fullExponent a 0) (fullExponent a 1) ((fullExponent_order a).trans (by omega))
  let K := max 1 (max B (∑ a,A a))
  refine ⟨K,le_max_left _ _,?_⟩
  intro u H hH hu hJ F hF hp hi c hc h1 hroot S j s
  have hS := seedFromCoeffs_smooth k u
  have hSc := seedFromCoeffs_centered k u
  have hψ := tangentMap_smooth (hS 2)
  have hψ0 := tangentMap_center hSc
  have hN := (centeredLiftedParentGraph hr hrk F c hc h1.continuousAt hroot hp).2.2.2
  have hp' : originalNormalPhase F (r+1+1) ![c 0,(0:PlaneVector) 0,(0:PlaneVector) 1]≠0 := by
    rwa [hc,physical_origin_vector]
  have hs := (originalNormalPhase_same_graph_smooth F (r+1) c 0 h1.continuousAt hroot hp').of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl (k-r-2))
  apply lower_intervals_of_graph_bounds hD j (hS (k-r-2)) hSc hJ _ c hs _ _ _ s
  · intro a
    exact (liftedAtlas_vertical_graph_slots hr hrk hD false _ F a).trans (PaperI.CollarGraph.graph_germ hN hψ.continuousAt hψ0 a)
  · intro a
    exact (lower_physical_le A hA hH (fun a => ha a H hH F hF hp hi c hc h1 hroot) a).trans
      (mul_le_mul_of_nonneg_right ((le_max_right B _).trans (le_max_right 1 _)) (by positivity))
  · intro i l hh
    exact (hNative u hH hu F hF hp hi c hc h1 hroot i l hh).trans
      (mul_le_mul_of_nonneg_right ((le_max_left B _).trans (le_max_right 1 _)) (by positivity))

end PaperI.CollarGraph
