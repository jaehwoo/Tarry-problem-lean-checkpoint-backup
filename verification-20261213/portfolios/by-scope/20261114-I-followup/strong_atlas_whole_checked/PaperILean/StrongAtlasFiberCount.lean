import PaperILean.StrongAtlasFiberUniqueness
import PaperILean.StrongAtlasReducedMap

noncomputable section

namespace PaperI.StrongAtlas

open Set Filter Matrix MvPolynomial
open scoped Topology
open StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open StrongAtlasFixedQuotient (constantRow outputComplementEquiv)
open StrongAtlasFixedQuotientInterfaces (zeroIndex)
open StrongAtlasFixedQuotientAlgebra (zeroInsert)

attribute [local irreducible] normalValue substitutedRestriction

private theorem atlasFiber_polynomial_rootCenter (D : ℕ) (w : Bool)
    (ψ : Tangent → Tangent) (y : AtlasFiberTargetRows D w → ℝ)
    (hψ : ContDiffAt ℝ (2*D : ℕ) ψ 0) (hψ0 : ψ 0=0)
    (x : AtlasFiberPoint D → ℝ)
    (hx : x ∈ projectionFiber (atlasFiberRelation D w) (Sum.elim (actualAtlasSeed D ψ) y)) :
    normalAtParameter D (dropConstant D (atlasFiber_phase D x),0) 1 (y (atlasFiber_originRow D w)) = 0 := by
  have h := ((atlasFiber_projection_iff D w _ y x).1 hx).2.1 ⟨0,by simp⟩
  have hph := atlasFiber_phase_zero_normalized D w _ y x hx
  let q := atlasFiber_coordinates D (actualAtlasSeed D ψ) x
  let c := y (atlasFiber_originRow D w)
  have hconst : (fun i => eval 0 (q i)) = (![c,0,0] : Fin 3 → ℝ) := by
    funext i
    fin_cases i
    · change eval 0 (atlasFiber_graph D x) = c
      rw [show (eval (0 : Tangent)) (atlasFiber_graph D x) = constantCoeff (atlasFiber_graph D x) by
        exact DFunLike.congr_fun MvPolynomial.eval_zero _]
      exact atlasFiber_fixed_center D w (actualAtlasSeed D ψ) y x hx
    · change eval 0 (atlasFiber_seed D (actualAtlasSeed D ψ) 0) = 0
      rw [show (eval (0 : Tangent)) (atlasFiber_seed D (actualAtlasSeed D ψ) 0) =
        constantCoeff (atlasFiber_seed D (actualAtlasSeed D ψ) 0) by
          exact DFunLike.congr_fun MvPolynomial.eval_zero _]
      exact atlasFiber_seed_actual_center D ψ hψ hψ0 0
    · change eval 0 (atlasFiber_seed D (actualAtlasSeed D ψ) 1) = 0
      rw [show (eval (0 : Tangent)) (atlasFiber_seed D (actualAtlasSeed D ψ) 1) =
        constantCoeff (atlasFiber_seed D (actualAtlasSeed D ψ) 1) by
          exact DFunLike.congr_fun MvPolynomial.eval_zero _]
      exact atlasFiber_seed_actual_center D ψ hψ hψ0 1
  change coeff 0 (substitutedRestriction D q 1 (atlasFiber_phase D x)) = 0 at h
  have hE : eval (0 : Tangent) (substitutedRestriction D q 1 (atlasFiber_phase D x)) = 0 :=
    (DFunLike.congr_fun MvPolynomial.eval_zero _).trans h
  unfold substitutedRestriction at hE
  rw [MvPolynomial.map_aeval] at hE
  have hf : (eval (0 : Tangent)).comp (algebraMap ℝ BiPoly) = RingHom.id ℝ := by
    ext v
    exact eval_C v
  rw [hf,hconst] at hE
  unfold normalAtParameter normalValue
  simp only [Prod.fst,Prod.snd,Pi.zero_apply]
  rw [hph]
  exact hE

private theorem actualAtlasLift_compare (D : ℕ) (w : Bool)
    (ψ : Tangent → Tangent) (Γ Γ' : CoefficientParameters D → ℝ)
    (a : NonconstantCoefficients D) (hψ : ContDiffAt ℝ (2*D : ℕ) ψ 0) (hψ0 : ψ 0=0)
    (hEq : Γ =ᶠ[𝓝 ((a,0) : CoefficientParameters D)] Γ') :
    retainedActualOutput D w ψ Γ =ᶠ[𝓝 a] retainedActualOutput D w ψ Γ' := by
  obtain ⟨U,hUeq,hUo,hU⟩ := eventually_nhds_iff.mp hEq
  have hP : ContinuousAt (fun p : NonconstantCoefficients D => (p,(0:Tangent))) a :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [hP.eventually (hUo.eventually_mem hU)] with a' ha'
  have ht : ContinuousAt (fun t : Tangent => (a',ψ t)) 0 :=
    continuousAt_const.prodMk hψ.continuousAt
  have ht0 : (a',ψ 0) ∈ U := by simpa only [hψ0] using ha'
  have hg : (fun t => Γ (a',ψ t)) =ᶠ[𝓝 (0:Tangent)] (fun t => Γ' (a',ψ t)) :=
    (ht.eventually (hUo.eventually_mem ht0)).mono (fun t ht => hUeq _ ht)
  funext row
  unfold retainedActualOutput
  rw [actualOutput_apply,actualOutput_apply]
  have hdrop : dropConstant D (zeroInsert (zeroIndex D) a')=a' := by
    funext j
    exact StrongAtlasFixedQuotientAlgebra.zeroInsert_complement _ a' j
  split_ifs
  · apply spatialTaylorCoeff_eq_of_germ
    have he1 : graphInSeed D ψ Γ (zeroInsert (zeroIndex D) a') =
        fun t => Γ (a',ψ t) := by funext t; rw [graphInSeed,graphSection,hdrop]
    have he2 : graphInSeed D ψ Γ' (zeroInsert (zeroIndex D) a') =
        fun t => Γ' (a',ψ t) := by funext t; rw [graphInSeed,graphSection,hdrop]
    rw [he1,he2]
    exact hg
  · apply spatialTaylorCoeff_eq_of_germ
    filter_upwards [hg] with t ht
    unfold scalarInSeed graphInSeed graphSection
    rw [hdrop,ht]

private theorem continuous_fiber_parameter (D : ℕ) :
    Continuous (fun x : AtlasFiberPoint D → ℝ => dropConstant D (atlasFiber_phase D x)) := by
  apply continuous_pi
  intro j
  exact continuous_apply (Sum.inl j.val : AtlasFiberPoint D)

private theorem neighborhood_isolates_retained (D : ℕ) (hD : 6≤D) (w : Bool)
    (ψ : Tangent → Tangent) (Γ : CoefficientParameters D → ℝ)
    (a : NonconstantCoefficients D)
    (h : HasFDerivAt (retainedActualOutput D w ψ Γ)
      (fderiv ℝ (retainedActualOutput D w ψ Γ) a) a)
    (hdet : ((LinearMap.toMatrix' (fderiv ℝ (retainedActualOutput D w ψ Γ) a).toLinearMap).submatrix
      (outputComplementEquiv w D hD) id).det ≠ 0) :
    ∀ᶠ z in 𝓝 a, retainedActualOutput D w ψ Γ z =
      retainedActualOutput D w ψ Γ a → z=a := by
  classical
  let eo := outputComplementEquiv w D hD
  let C : (RetainedRows w D → ℝ) ≃L[ℝ] NonconstantCoefficients D :=
    (LinearEquiv.funCongrLeft ℝ ℝ eo).toContinuousLinearEquiv
  let L := fderiv ℝ (retainedActualOutput D w ψ Γ) a
  let T : NonconstantCoefficients D →L[ℝ] NonconstantCoefficients D :=
    (C : (RetainedRows w D → ℝ) →L[ℝ] NonconstantCoefficients D).comp L
  have hmat : LinearMap.toMatrix' T.toLinearMap = (LinearMap.toMatrix' L.toLinearMap).submatrix eo id := by
    ext i j
    rw [LinearMap.toMatrix'_apply,Matrix.submatrix_apply,LinearMap.toMatrix'_apply]
    rfl
  have hT : LinearMap.det T.toLinearMap ≠ 0 := by
    rw [← LinearMap.det_toMatrix',hmat]
    exact hdet
  let E := T.toContinuousLinearEquivOfDetNeZero hT
  have hb : ∃ K : ℝ, ∀ z, ‖z‖ ≤ K * ‖L z‖ := by
    refine ⟨‖(E.symm : NonconstantCoefficients D →L[ℝ] NonconstantCoefficients D)‖ *
      ‖(C : (RetainedRows w D → ℝ) →L[ℝ] NonconstantCoefficients D)‖, ?_⟩
    intro z
    have h₁ : ‖z‖ ≤ ‖(E.symm : NonconstantCoefficients D →L[ℝ] NonconstantCoefficients D)‖ *
        ‖C (L z)‖ := by
      have h := (E.symm : NonconstantCoefficients D →L[ℝ] NonconstantCoefficients D).le_opNorm (E z)
      change ‖E.symm (E z)‖ ≤ _ at h
      rw [E.symm_apply_apply] at h
      exact h
    exact h₁.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((C : (RetainedRows w D → ℝ) →L[ℝ] NonconstantCoefficients D).le_opNorm (L z)) (norm_nonneg _))
  have ht := h.eventually_ne (c := retainedActualOutput D w ψ Γ a) hb
  rw [eventually_nhdsWithin_iff] at ht
  apply ht.mono
  intro z hz he
  by_contra hne
  exact hz (by simpa using hne) he

private theorem eventual_same_Gamma_at_root (D : ℕ)
    (Γ Γ' : CoefficientParameters D → ℝ) (a : NonconstantCoefficients D) (c : ℝ)
    (hΓ : ContinuousAt Γ (a,0)) (hA : Γ (a,0)=c)
    (hR : ∀ᶠ p in 𝓝 ((a,0) : CoefficientParameters D), normalAtParameter D p 1 (Γ p)=0)
    (hU : ∀ᶠ u in 𝓝 (((a,0),c) : CoefficientParameters D × ℝ),
      normalAtParameter D u.1 1 u.2=0 → u.2=Γ' u.1) :
    Γ =ᶠ[𝓝 ((a,0) : CoefficientParameters D)] Γ' := by
  have hc : ContinuousAt (fun p : CoefficientParameters D => (p,Γ p)) (a,0) :=
    continuousAt_id.prodMk hΓ
  have he : ∀ᶠ u in 𝓝 (((a,0),Γ (a,0)) : CoefficientParameters D × ℝ),
      normalAtParameter D u.1 1 u.2=0 → u.2=Γ' u.1 := by simpa only [hA] using hU
  filter_upwards [hc.eventually he,hR] with p hp hr
  exact hp hr


private theorem atlasLift_isolated_in_fiber (D : ℕ) (hD : 6≤D) (w : Bool)
    (ψ : Tangent → Tangent) (Γ : CoefficientParameters D → ℝ)
    (a : NonconstantCoefficients D)
    (y : AtlasFiberTargetRows D w → ℝ)
    (hψ : ContDiffAt ℝ (2*D : ℕ) ψ 0) (hψ0 : ψ 0=0)
    (hΓ : ContDiffAt ℝ (2*D : ℕ) Γ (a,0))
    (hR : ∀ᶠ p in 𝓝 ((a,0) : CoefficientParameters D), normalAtParameter D p 1 (Γ p)=0)
    (hP : normalAtParameter D (a,0) 2 (Γ (a,0)) ≠ 0)
    (hY : retainedActualOutput D w ψ Γ a=y)
    (hDeriv : DifferentiableAt ℝ (retainedActualOutput D w ψ Γ) a)
    (hDet : ((LinearMap.toMatrix' (fderiv ℝ (retainedActualOutput D w ψ Γ) a).toLinearMap).submatrix
      (outputComplementEquiv w D hD) id).det ≠ 0) :
    let S := projectionFiber (atlasFiberRelation D w) (Sum.elim (actualAtlasSeed D ψ) y)
    let x := actualAtlasLift D ψ Γ a
    ∀ᶠ z in 𝓝 x, z ∈ S → z=x := by
  dsimp only
  let S := projectionFiber (atlasFiberRelation D w) (Sum.elim (actualAtlasSeed D ψ) y)
  let x := actualAtlasLift D ψ Γ a
  let c := Γ (a,0)
  have hpar : ContinuousAt (fun v : Tangent => (a,v)) 0 :=
    continuousAt_const.prodMk continuousAt_id
  have hx' := atlasFiber_projection_actual D hD w ψ Γ a hψ hψ0 hΓ (hpar.eventually hR)
  have hx : x ∈ S := by simpa only [hY] using hx'
  have hy : c = y (atlasFiber_originRow D w) := by
    exact (atlasFiber_graph_actual_center D ψ Γ a hψ hψ0 hΓ).symm.trans
      (atlasFiber_fixed_center D w (actualAtlasSeed D ψ) y x hx)
  have hr := hR.self_of_nhds
  obtain ⟨Ξ,Ω,hΞ0,hO,hB,hSmooth,hGood,hUnique,hFixed⟩ :=
    atlasFiber_local_simpleRoot D a c hr hP
  have hΓeq : Γ =ᶠ[𝓝 ((a,0) : CoefficientParameters D)] Ξ :=
    eventual_same_Gamma_at_root D Γ Ξ a c hΓ.continuousAt rfl hR hUnique
  have hG : retainedActualOutput D w ψ Γ =ᶠ[𝓝 a] retainedActualOutput D w ψ Ξ :=
    actualAtlasLift_compare D w ψ Γ Ξ a hψ hψ0 hΓeq
  have hIso := neighborhood_isolates_retained D hD w ψ Γ a hDeriv.hasFDerivAt hDet
  let pz := fun z : AtlasFiberPoint D → ℝ => dropConstant D (atlasFiber_phase D z)
  have hp0 : pz x = a := actualAtlasLift_phase_recovery D ψ Γ a
  have hpz : Tendsto pz (𝓝 x) (𝓝 a) := by
    have h : ContinuousAt pz x := (continuous_fiber_parameter D).continuousAt
    simpa only [ContinuousAt,hp0] using h
  have hpa : Tendsto (fun b : NonconstantCoefficients D => (b,(0:Tangent)))
      (𝓝 a) (𝓝 ((a,0): CoefficientParameters D)) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto
  have hOn : ∀ᶠ b in 𝓝 a, (b,0)∈Ω := hpa.eventually (hO.eventually_mem hB)
  have hevent := hpa.eventually hFixed
  filter_upwards [hpz.eventually hIso,hpz.eventually hG,hpz.eventually hOn,hpz.eventually hevent] with z hI hE hOZ hZ hz
  have hn : ((2*D : ℕ) : WithTop ℕ∞) ≤ (2*D+3 : ℕ) := by
    exact_mod_cast (Nat.le_add_right (2*D) 3)
  have hZsmooth : ContDiffAt ℝ (2*D : ℕ) Ξ (pz z,0) :=
    (hSmooth.contDiffAt (hO.mem_nhds hOZ)).of_le hn
  have hZpar : ContinuousAt (fun v : Tangent => (pz z,v)) 0 :=
    continuousAt_const.prodMk continuousAt_id
  have hZroot := (hZpar.eventually (hO.eventually_mem hOZ)).mono
    (fun v hv => (hGood (pz z,v) hv).1)
  have hRootZ := atlasFiber_polynomial_rootCenter D w ψ y hψ hψ0 z hz
  have hcZ : Ξ (pz z,0)=c := hZ (hy.symm ▸ hRootZ)
  obtain ⟨hX,hRead⟩ := atlasFiber_lift_recovery D hD w ψ Ξ hψ hψ0 z y hz hZsmooth
    hZroot (hcZ.trans hy) (hGood (pz z,0) hOZ).2
  have hpa' : pz z=a := hI (hE.trans (hRead.trans hY.symm))
  have hΓa : ContDiffAt ℝ (2*D : ℕ) Ξ (a,0) :=
    (hSmooth.contDiffAt (hO.mem_nhds hB)).of_le hn
  have hpx : dropConstant D (atlasFiber_phase D x) = a := hp0
  have hArecover := atlasFiber_lift_recovery D hD w ψ Ξ hψ hψ0 x y hx
    (hpx.symm ▸ hΓa)
    (by
      rw [hpx]
      exact (hpar.eventually (hO.eventually_mem hB)).mono (fun v hv => (hGood (a,v) hv).1))
    (by rw [hpx]; exact hΞ0.trans hy)
    (by rw [hpx]; exact (hGood (a,0) hB).2)
  exact (hX.trans (congrArg (actualAtlasLift D ψ Ξ) (hpa'.trans hp0.symm))).trans hArecover.1.symm

private theorem component_isolated_in_fiber {A : Type} [TopologicalSpace A] [T1Space A]
    {S : Set A} (x : S)
    (hx : ∀ᶠ y in 𝓝 x.val, y ∈ S → y=x.val) :
    connectedComponent x = {x} := by
  have hOpen : IsOpen ({x} : Set S) := by
    rw [isOpen_singleton_iff_nhds_eq_pure,le_antisymm_iff]
    refine ⟨?_,pure_le_nhds _⟩
    apply le_pure_iff.mpr
    have h := continuous_subtype_val.continuousAt.eventually hx
    exact h.mono (fun y hy => Subtype.ext (hy y.property))
  exact subset_antisymm
    (IsClopen.connectedComponent_subset ⟨isClosed_singleton,hOpen⟩ (mem_singleton x))
    (singleton_subset_iff.mpr mem_connectedComponent)

theorem strong_atlas_uniform_regular_fibers (D : ℕ) (hD : 6≤D) (w : Bool)
    (hCells : PublishedSemialgebraicCellDecomposition)
    (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQQE : PublishedQuantitativeRealQE) :
    ∃ N : ℕ, ∀ (ψ : Tangent → Tangent) (Γ : CoefficientParameters D → ℝ)
      (U : Set (NonconstantCoefficients D)) (y : AtlasFiberTargetRows D w → ℝ),
      ContDiffAt ℝ (2*D : ℕ) ψ 0 → ψ 0=0 →
      (∀ a ∈ U, ContDiffAt ℝ (2*D : ℕ) Γ (a,0) ∧
        (∀ᶠ p in 𝓝 ((a,0) : CoefficientParameters D), normalAtParameter D p 1 (Γ p)=0) ∧
        normalAtParameter D (a,0) 2 (Γ (a,0)) ≠ 0 ∧
        DifferentiableAt ℝ (retainedActualOutput D w ψ Γ) a ∧
        ((LinearMap.toMatrix' (fderiv ℝ (retainedActualOutput D w ψ Γ) a).toLinearMap).submatrix
          (outputComplementEquiv w D hD) id).det ≠ 0) →
      Finite {a : NonconstantCoefficients D | a∈U ∧ retainedActualOutput D w ψ Γ a=y} ∧
      Nat.card {a : NonconstantCoefficients D | a∈U ∧ retainedActualOutput D w ψ Γ a=y}≤N := by
  obtain ⟨N,hN⟩ := published_definable_component_and_geometric_fiber_bound
    hCells hHardt hQQE (atlasFiberRelation D w) (atlasFiberRelation_definable D w)
  refine ⟨N,?_⟩
  intro ψ Γ U y hψ hψ0 hReg
  let S := projectionFiber (atlasFiberRelation D w) (Sum.elim (actualAtlasSeed D ψ) y)
  let X := {a : NonconstantCoefficients D | a∈U ∧ retainedActualOutput D w ψ Γ a=y}
  have hl (a : X) : actualAtlasLift D ψ Γ a.val ∈ S := by
    have ha := hReg a.val a.property.1
    have hpar : ContinuousAt (fun v : Tangent => (a.val,v)) 0 :=
      continuousAt_const.prodMk continuousAt_id
    have h := atlasFiber_projection_actual D hD w ψ Γ a.val hψ hψ0 ha.1
      (hpar.eventually ha.2.1)
    simpa only [a.property.2] using h
  let L : X → S := fun a => ⟨actualAtlasLift D ψ Γ a.val,hl a⟩
  let P : X → ConnectedComponents S := fun a => L a
  have hIso (a : X) : connectedComponent (L a) = {L a} := by
    obtain ⟨hG,hR,hP,hD',hJac⟩ := hReg a.val a.property.1
    apply component_isolated_in_fiber
    exact atlasLift_isolated_in_fiber D hD w ψ Γ a.val y hψ hψ0 hG hR hP a.property.2 hD' hJac
  have hInj : Function.Injective P := by
    intro a b h
    have hp := ConnectedComponents.coe_eq_coe'.mp h
    rw [hIso b] at hp
    have he : L a = L b := mem_singleton_iff.mp hp
    have hc := congrArg (fun z : S => dropConstant D (atlasFiber_phase D z.val)) he
    exact Subtype.ext ((actualAtlasLift_phase_recovery D ψ Γ a.val).symm.trans
      (hc.trans (actualAtlasLift_phase_recovery D ψ Γ b.val)))
  have hc := (hN (Sum.elim (actualAtlasSeed D ψ) y)).1
  letI : Finite (ConnectedComponents S) := hc.1
  exact ⟨Finite.of_injective P hInj,(Nat.card_le_card_of_injective P hInj).trans hc.2⟩

end PaperI.StrongAtlas
