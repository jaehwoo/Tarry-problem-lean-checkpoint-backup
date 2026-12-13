import PaperILean.NullSliceCanonicalRoot
import PaperILean.ParentLiftWhole

/-! The accepted degree-D determinant evaluated on a single selected
coefficient family through every centered admissible graph. -/

noncomputable section
namespace PaperI.NullSlice

open Filter Set Matrix
open scoped Topology
open ParentLift
open StrongAtlas StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open StrongAtlasFixedQuotientInterfaces (zeroIndex)
open StrongAtlasFixedQuotientAlgebra (zeroInsert)
open DerivativeAtlasClosure (coordinateJacobian)

theorem centeredGraphRoot_open_data {D : ℕ} (a : NonconstantCoefficients D)
    (c : Tangent → ℝ) (hc0 : c 0 = 0) (hc : ContinuousAt c 0)
    (hRoot : ∀ᶠ v in 𝓝 (0 : Tangent), normalAtParameter D (a,v) 1 (c v) = 0)
    (hPivot : normalAtParameter D (a,0) 2 0 ≠ 0) :
    ∃ Ω : Set (CoefficientParameters D),
      IsOpen Ω ∧ (a,0) ∈ Ω ∧ ContDiffOn ℝ (2*D+3 : ℕ) (centeredGraphRoot D) Ω ∧
      (∀ p ∈ Ω, normalAtParameter D p 1 (centeredGraphRoot D p) = 0 ∧
        normalAtParameter D p 2 (centeredGraphRoot D p) ≠ 0) ∧
      ((fun v => centeredGraphRoot D (a,v)) =ᶠ[𝓝 (0 : Tangent)] c) := by
  have h0 : normalAtParameter D (a,0) 1 0 = 0 := by
    have ht := hRoot.self_of_nhds
    rwa [hc0] at ht
  obtain ⟨Γ,V,hΓ,hV,ha,hΓsmooth,hReg,hUnique,_⟩ :=
    atlasFiber_local_simpleRoot D a 0 h0 hPivot
  have hs := hΓsmooth.contDiffAt (hV.mem_nhds ha)
  have hr : ∀ᶠ p in 𝓝 ((a,0) : CoefficientParameters D), normalAtParameter D p 1 (Γ p) = 0 :=
    (hV.eventually_mem ha).mono (fun p hp => (hReg p hp).1)
  have he := centeredGraphRoot_eq_local a Γ hs.continuousAt hΓ hr hUnique
  obtain ⟨W,hEq,hWo,hWa⟩ := eventually_nhds_iff.mp he
  let Ω := V ∩ W
  have hOn : EqOn (centeredGraphRoot D) Γ Ω := fun z hz => hEq z hz.2
  have hp : ContinuousAt (fun t : Tangent => ((a,t),c t)) 0 :=
    (continuousAt_const.prodMk continuousAt_id).prodMk hc
  have hu : ∀ᶠ t in 𝓝 (0 : Tangent),
      normalAtParameter D (a,t) 1 (c t) = 0 → c t = Γ (a,t) := by
    have hU : ∀ᶠ z : CoefficientParameters D × ℝ in 𝓝 ((a,0),c 0),
        normalAtParameter D z.1 1 z.2 = 0 → z.2 = Γ z.1 := by
      rw [hc0]
      exact hUnique
    exact hp.eventually hU
  have hG : (fun v : Tangent => centeredGraphRoot D (a,v)) =ᶠ[𝓝 (0 : Tangent)]
      (fun v => Γ (a,v)) :=
    he.comp_tendsto (continuousAt_const.prodMk continuousAt_id).tendsto
  refine ⟨Ω,hV.inter hWo,⟨ha,hWa⟩,(hΓsmooth.mono inter_subset_left).congr hOn,?_,?_⟩
  · intro z hz
    rw [hOn hz]
    exact hReg z hz.1
  · apply hG.trans
    filter_upwards [hRoot,hu] with t ht ht'
    exact (ht' ht).symm

private theorem retained_output_from_full (D : ℕ) (w : Bool)
    (ψ : Tangent → Tangent) (Γ : CoefficientParameters D → ℝ)
    (a : NonconstantCoefficients D)
    (hF : ContDiffAt ℝ 1 (actualOutput D w ψ Γ) (zeroInsert (zeroIndex D) a)) :
    ContDiffAt ℝ 1 (retainedActualOutput D w ψ Γ) a := by
  let i := zeroInsertContinuous D
  let o := keepOutputContinuous D w
  have h' : ContDiffAt ℝ 1 (actualOutput D w ψ Γ) (i a) := by
    simpa only [i,zeroInsertContinuous_apply] using hF
  have hf : retainedActualOutput D w ψ Γ = o ∘ actualOutput D w ψ Γ ∘ i := by
    funext F row
    change actualOutput D w ψ Γ (zeroInsert (zeroIndex D) F) row.val = actualOutput D w ψ Γ (i F) row.val
    rw [zeroInsertContinuous_apply]
  rw [hf]
  exact o.contDiff.contDiffAt.comp a (h'.comp a i.contDiff.contDiffAt)

/-- This Jacobian identity is the accepted one with the graph family fixed
through all normalized coefficient points. It yields full-map smoothness
also for the derivative critical-value constant when that row is appended. -/
theorem centeredDegree_atlas_signed {D : ℕ} (hD : 6≤D) (w : Bool)
    (ψ : Tangent → Tangent) (M : Tangent ≃L[ℝ] Tangent)
    (hψ0 : ψ 0 = 0) (hψ1 : HasFDerivAt ψ (M : Tangent →L[ℝ] Tangent) 0)
    (hψ : ContDiffAt ℝ (2*D+1 : ℕ) ψ 0)
    (a : NonconstantCoefficients D) (c : Tangent → ℝ)
    (hc0 : c 0 = 0) (hc1 : HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0)
    (hRoot : ∀ᶠ v in 𝓝 (0 : Tangent), normalAtParameter D (a,v) 1 (c v) = 0)
    (hPivot : normalAtParameter D (a,0) 2 0 ≠ 0) :
    let Γ := centeredGraphRoot D
    let p := normalAtParameter D (a,0) 2 0
    (∀ F : FullCoefficients D, dropConstant D F = a →
      ContDiffAt ℝ 1 (actualOutput D w ψ Γ) F) ∧
    ContDiffAt ℝ 1 (retainedActualOutput D w ψ Γ) a ∧
    (-p)^((D-2)^2+2) * actualRetainedJacobian D hD w ψ Γ a =
      quadraticDet D hD w (spatialTaylorCoeff 2 0 (c ∘ ψ))
        (spatialTaylorCoeff 1 1 (c ∘ ψ)) (spatialTaylorCoeff 0 2 (c ∘ ψ)) *
      (tangentialMatrix (M : Tangent →L[ℝ] Tangent)).det ^ chi D := by
  dsimp only
  let Γ := centeredGraphRoot D
  obtain ⟨Ω,hΩ,ha,hΓ,hReg,hΓc⟩ := centeredGraphRoot_open_data a c hc0 hc1.continuousAt hRoot hPivot
  have hFull (F : FullCoefficients D) (hF : dropConstant D F = a) :
      ContDiffAt ℝ 1 (actualOutput D w ψ Γ) F := by
    have h := hΓ.contDiffAt (hΩ.mem_nhds ha)
    have hd : ContDiffAt ℝ (2*D+1 : ℕ) Γ (baseParameter D F) := by
      change ContDiffAt ℝ (2*D+1 : ℕ) Γ (dropConstant D F,0)
      rw [hF]
      exact h.of_le (by exact_mod_cast (show 2*D+1 ≤ 2*D+3 by omega))
    exact actualOutput_joint_contDiffAt D hD w Γ ψ F hψ0 hψ hd
  have hZ : dropConstant D (zeroInsert (zeroIndex D) a) = a := by
    funext j
    exact StrongAtlasFixedQuotientAlgebra.zeroInsert_complement _ _ _
  refine ⟨hFull,retained_output_from_full D w ψ Γ a (hFull _ hZ),?_⟩
  exact actual_strongAtlas_signed_formula D hD w ψ M a c Γ Ω hΩ ha hΓ
    (fun p hp => (hReg p hp).1) (fun p hp => (hReg p hp).2) hψ0 hψ1
    (hψ.of_le (by exact_mod_cast (Nat.le_succ (2*D)))) hc0 hc1 hΓc

end PaperI.NullSlice
