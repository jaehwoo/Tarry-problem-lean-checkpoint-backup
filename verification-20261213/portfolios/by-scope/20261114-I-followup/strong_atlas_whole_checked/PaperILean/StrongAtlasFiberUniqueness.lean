import PaperILean.StrongAtlasFiberLifts
import PaperILean.RegularCoefficientFiberTopology

noncomputable section

namespace PaperI.StrongAtlas

open Set Filter MvPolynomial
open scoped Topology ContDiff
open StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open StrongAtlasFixedQuotient (constantRow)
open StrongAtlasFixedQuotientInterfaces (zeroIndex)
open StrongAtlasFixedQuotientAlgebra (zeroInsert)

attribute [local irreducible] normalValue substitutedRestriction

def atlasFiber_originRow (D : ℕ) (w : Bool) : AtlasFiberTargetRows D w :=
  ⟨⟨(1,0,0),Or.inr (Or.inr (Or.inl ⟨rfl,Or.inl (by cases w <;> simp [indexBound])⟩))⟩,
    fun h => by have := congrArg (fun r : SelectedRow w D => r.val.1) h; contradiction⟩

theorem atlasFiber_fixed_center (D : ℕ) (w : Bool) (s : AtlasSeed D → ℝ)
    (y : AtlasFiberTargetRows D w → ℝ) (x : AtlasFiberPoint D → ℝ)
    (hx : x ∈ projectionFiber (atlasFiberRelation D w) (Sum.elim s y)) :
    constantCoeff (atlasFiber_graph D x) = y (atlasFiber_originRow D w) := by
  have h := ((atlasFiber_projection_iff D w s y x).1 hx).2.2 (atlasFiber_originRow D w)
  unfold atlasFiber_readout at h
  have he : rowExponent 0 0 = 0 := by simp [rowExponent,QuadraticGridRestriction.rowExponent]
  change (if (1:ℕ)=1 then coeff (rowExponent 0 0) (atlasFiber_graph D x) else _) = _ at h
  simpa only [if_pos rfl,he] using h

theorem atlasFiber_phase_zero_normalized (D : ℕ) (w : Bool) (s : AtlasSeed D → ℝ)
    (y : AtlasFiberTargetRows D w → ℝ) (x : AtlasFiberPoint D → ℝ)
    (hx : x ∈ projectionFiber (atlasFiberRelation D w) (Sum.elim s y)) :
    zeroInsert (zeroIndex D) (dropConstant D (atlasFiber_phase D x)) = atlasFiber_phase D x := by
  classical
  have h := ((atlasFiber_projection_iff D w s y x).1 hx).1
  ext i
  by_cases hi : i = zeroIndex D
  · subst i
    rw [StrongAtlasFixedQuotientAlgebra.zeroInsert_at,h]
  · exact StrongAtlasFixedQuotientAlgebra.zeroInsert_complement (zeroIndex D)
      (dropConstant D (atlasFiber_phase D x)) ⟨i,hi⟩

theorem atlasFiber_lift_recovery (D : ℕ) (hD : 6≤D) (w : Bool)
    (ψ : Tangent → Tangent) (Γ : CoefficientParameters D → ℝ)
    (hψ : ContDiffAt ℝ (2*D : ℕ) ψ 0) (hψ0 : ψ 0=0)
    (x : AtlasFiberPoint D → ℝ)
    (y : AtlasFiberTargetRows D w → ℝ)
    (hx : x ∈ projectionFiber (atlasFiberRelation D w) (Sum.elim (actualAtlasSeed D ψ) y))
    (hΓ : ContDiffAt ℝ (2*D : ℕ) Γ (dropConstant D (atlasFiber_phase D x),0))
    (hRoot : ∀ᶠ v in 𝓝 (0 : Tangent),
      normalAtParameter D (dropConstant D (atlasFiber_phase D x),v) 1
        (Γ (dropConstant D (atlasFiber_phase D x),v)) = 0)
    (hCenter : Γ (dropConstant D (atlasFiber_phase D x),0) = y (atlasFiber_originRow D w))
    (hPivot : normalAtParameter D (dropConstant D (atlasFiber_phase D x),0) 2
      (Γ (dropConstant D (atlasFiber_phase D x),0)) ≠ 0) :
    x = actualAtlasLift D ψ Γ (dropConstant D (atlasFiber_phase D x)) ∧
    retainedActualOutput D w ψ Γ (dropConstant D (atlasFiber_phase D x)) = y := by
  let a := dropConstant D (atlasFiber_phase D x)
  let x' := actualAtlasLift D ψ Γ a
  let s := actualAtlasSeed D ψ
  let c := y (atlasFiber_originRow D w)
  have hp := (atlasFiber_projection_iff D w s y x).1 hx
  have hp' := (atlasFiber_projection_iff D w s (retainedActualOutput D w ψ Γ a) x').1
    (atlasFiber_projection_actual D hD w ψ Γ a hψ hψ0 hΓ hRoot)
  have hPhase : atlasFiber_phase D x' = atlasFiber_phase D x :=
    atlasFiber_phase_zero_normalized D w s y x hx
  have hv : normalValue D (atlasFiber_phase D x) 2 ![c,0,0] ≠ 0 := by
    unfold normalAtParameter at hPivot
    simp only [Prod.fst,Prod.snd,Pi.zero_apply] at hPivot
    rw [hCenter] at hPivot
    exact hPhase ▸ hPivot
  have hRootx (e : Fin 2 →₀ ℕ) (he : e.degree≤2*D) :
      coeff e (substitutedRestriction D
        ![atlasFiber_graph D x,atlasFiber_seed D s 0,atlasFiber_seed D s 1] 1
        (atlasFiber_phase D x)) = 0 :=
    hp.2.1 ⟨e,he⟩
  have hRootx' (e : Fin 2 →₀ ℕ) (he : e.degree≤2*D) :
      coeff e (substitutedRestriction D
        ![atlasFiber_graph D x',atlasFiber_seed D s 0,atlasFiber_seed D s 1] 1
        (atlasFiber_phase D x)) = 0 := by
    rw [← hPhase]
    exact hp'.2.1 ⟨e,he⟩
  have hC : constantCoeff (atlasFiber_graph D x) = c :=
    atlasFiber_fixed_center D w s y x hx
  have hC' : constantCoeff (atlasFiber_graph D x') = c :=
    (atlasFiber_graph_actual_center D ψ Γ a hψ hψ0 hΓ).trans hCenter
  have hJet := normal_restriction_graph_jet_unique D (2*D) (atlasFiber_phase D x)
    (atlasFiber_graph D x) (atlasFiber_graph D x') (atlasFiber_seed D s 0) (atlasFiber_seed D s 1)
    c hC hC' (atlasFiber_seed_actual_center D ψ hψ hψ0 0)
    (atlasFiber_seed_actual_center D ψ hψ hψ0 1) hv hRootx hRootx'
  have he : x = x' := by
    funext k
    cases k with
    | inl k => exact congrFun hPhase.symm k
    | inr k =>
      have h := hJet k.val k.property
      simpa only [atlasFiber_graph,coeff_tangentJetPolynomial] using h
  refine ⟨he,?_⟩
  funext j
  rw [← hp'.2.2 j, ← he]
  exact hp.2.2 j

/-- A single point in a lifted fiber supplies a continuous simple-root chart
in its entire nearby coefficient neighborhood. The branch is fixed through
that very root, including when its center is nonzero. -/
theorem atlasFiber_local_simpleRoot (D : ℕ) (a : NonconstantCoefficients D) (c : ℝ)
    (hRoot : normalAtParameter D (a,0) 1 c = 0)
    (hPivot : normalAtParameter D (a,0) 2 c ≠ 0) :
    ∃ (Γ : CoefficientParameters D → ℝ) (Ω : Set (CoefficientParameters D)),
      Γ (a,0) = c ∧ IsOpen Ω ∧ (a,0)∈Ω ∧
      ContDiffOn ℝ ((2*D+3 : ℕ) : WithTop ℕ∞) Γ Ω ∧
      (∀ p ∈ Ω, normalAtParameter D p 1 (Γ p) = 0 ∧
        normalAtParameter D p 2 (Γ p) ≠ 0) ∧
      (∀ᶠ u in 𝓝 (((a,0),c) : CoefficientParameters D × ℝ),
        normalAtParameter D u.1 1 u.2=0 → u.2=Γ u.1) ∧
      ∀ᶠ p in 𝓝 ((a,0) : CoefficientParameters D),
        normalAtParameter D p 1 c = 0 → Γ p = c := by
  let n : WithTop ℕ∞ := (2*D+3 : ℕ)
  let g : CoefficientParameters D × ℝ → ℝ := fun u => normalAtParameter D u.1 1 u.2
  let p0 : CoefficientParameters D := (a,0)
  let v := normalAtParameter D p0 2 c
  let L : ℝ ≃L[ℝ] ℝ := (LinearEquiv.smulOfNeZero ℝ ℝ v hPivot).toContinuousLinearEquiv
  have hL : HasFDerivAt (fun z : ℝ => g (p0,z)) (L : ℝ →L[ℝ] ℝ) c := by
    have h := (normalAtParameter_hasDerivAt_x D p0 1 c).hasFDerivAt
    have he : (L : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v := by
      apply ContinuousLinearMap.ext
      intro t
      change v*t=t*v
      ring
    rw [he]
    exact h
  have hn : (1 : WithTop ℕ∞) ≤ n := by dsimp [n]; exact_mod_cast (show 1 ≤ 2*D+3 by omega)
  have hg : ContDiffAt ℝ n g (p0,c) := (normalAtParameter_joint_contDiff D 1 n).contDiffAt
  obtain ⟨Γ,hΓ0,hΓsmooth,hΓroot,hΓunique⟩ :=
    PaperI.original_parameter_local_zero g p0 c n hn hg hRoot L hL
  have hΓpivot : ∀ᶠ p in 𝓝 p0, normalAtParameter D p 2 (Γ p) ≠ 0 := by
    have hc : ContinuousAt (fun p => normalAtParameter D p 2 (Γ p)) p0 :=
      (normalAtParameter_joint_contDiff D 2 n).continuous.continuousAt.comp
        (continuousAt_id.prodMk hΓsmooth.continuousAt)
    exact hc.eventually_ne (by simpa only [hΓ0] using hPivot)
  have hnear := hΓroot.and hΓpivot
  obtain ⟨V,hVsub,hVopen,hVmem⟩ := eventually_nhds_iff.mp hnear
  have hnfinite : n ≠ (∞ : WithTop ℕ∞) := by
    dsimp only [n]
    intro h
    have h' : (((2*D+3 : ℕ) : ℕ∞) : WithTop ℕ∞) = ((⊤ : ℕ∞) : WithTop ℕ∞) := h
    exact ENat.coe_ne_top _ (WithTop.coe_inj.mp h')
  obtain ⟨U,hUopen,hUmem,hUsm⟩ := hΓsmooth.contDiffOn' (m := n) le_rfl
    (fun h => (hnfinite h).elim)
  have hS : ContDiffOn ℝ n Γ U := by simpa using hUsm
  refine ⟨Γ,U ∩ V,hΓ0,hUopen.inter hVopen,⟨hUmem,hVmem⟩,hS.mono inter_subset_left,?_,hΓunique,?_⟩
  · exact fun p hp => hVsub p hp.2
  have hconst : ContinuousAt (fun p : CoefficientParameters D => (p,c)) p0 :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [hconst.eventually hΓunique] with p hp hp1
  exact (hp hp1).symm

end PaperI.StrongAtlas
